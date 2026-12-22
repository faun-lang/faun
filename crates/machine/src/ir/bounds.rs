//! What the comparison an arm sits under says about a value.
//!
//! A class says what a value can be anywhere it is read. Under `v < 4`, `v`
//! can be less than its class says, and a conversion of it to two bits
//! there takes nothing off. A class cannot say that, since the same value
//! is read outside the arm too, so each target would have to find it out
//! for itself; this finds it once.

use std::collections::{BTreeMap, BTreeSet};

use super::model::{Exit, Range};
use super::{Binary, Class, Op, Program, RegionId, Relation, ValueId, Width, model::Comparison};

/// Which conversions take nothing off, indexed by what each writes.
///
/// A conversion is one where every value reaching it, on the path to it,
/// is already below what it keeps: a target may read its value where it
/// stands. The source may already have proved the fit. Otherwise use
/// the enclosing branch, the value's class and the width of its load.
#[must_use]
pub fn conversions_taking_nothing(program: &Program) -> Vec<bool> {
    walked(program).whole
}

/// Which divisions and remainders divide by a number that cannot be zero
/// where they are, indexed by what each writes, so that a target need not
/// test it.
///
/// Such a divisor is a constant other than zero, a class that excludes
/// zero, a value an enclosing arm has tested, or a loop parameter that
/// every edge into the loop passes such a value.
#[must_use]
pub fn nonzero_divisors(program: &Program) -> Vec<bool> {
    walked(program).divisors
}

/// The greatest each branch's results can be, where its arms show less than
/// their classes say: an arm under `v < c` that answers `v` answers below
/// `c`. Then the greatest each loop parameter can be, where a rule
/// recognizes how it counts. Both are indexed by value; `None` where
/// nothing tighter is known.
///
/// The loop rules are checked once against the loop's continue edges,
/// never repeated until they settle. A parameter that starts at most `hi`
/// and that every continue edge passes on as itself less one, on a path
/// where it is not zero, or where what it passes on is not zero and it
/// starts other than zero, stays at most `hi`. One that every edge passes
/// on as itself plus one, on a path where it is below `n`, which is at most
/// `N`, stays at most the larger of `hi` and `N`. One that every edge
/// passes on as itself plus one, beside one counting down to zero by those
/// rules from at most `h`, keeps their sum, so stays at most `hi + h`,
/// where a byte holds that and the word is at most 16 bits. One that every
/// edge passes on as itself stays at most `hi`, though one starting at a
/// constant is left to be that constant. A loop's first
/// value may also be a sum of two bounded values, or one less than a value
/// not zero, bounded one step from its operands. Anything else is not
/// bounded.
#[must_use]
pub(super) fn highs(program: &Program) -> (Vec<Option<u64>>, Vec<Option<u64>>) {
    let walk = walked(program);
    (walk.highs, walk.params)
}

fn walked(program: &Program) -> Walk<'_> {
    let guards = Guards::of(program);
    let mut walk = Walk {
        program,
        definitions: program.definitions(),
        guards,
        bounds: Vec::new(),
        whole: vec![false; program.values_count()],
        highs: vec![None; program.values_count()],
        params: vec![None; program.values_count()],
        nonzero: Vec::new(),
        divisors: vec![false; program.values_count()],
    };
    for function in program.functions() {
        if let Some(body) = function.body() {
            walk.region(body);
        }
    }
    walk
}

struct Guards {
    constants: Vec<Option<u64>>,
    comparisons: Vec<Option<Comparison>>,
    /// The greatest a value a comparison, or a load narrower than a word,
    /// yields can be.
    loaded: Vec<Option<u64>>,
}

impl Guards {
    fn of(program: &Program) -> Self {
        let mut constants = vec![None; program.values_count()];
        let mut comparisons = vec![None; program.values_count()];
        let mut loaded = vec![None; program.values_count()];
        for function in program.functions() {
            let Some(body) = function.body() else {
                continue;
            };
            for (op, results) in program.walk_within(body) {
                match *op {
                    Op::Constant { value } => constants[results[0].index()] = Some(value),
                    Op::NaturalConstant(data) => {
                        constants[results[0].index()] = natural_word(program.datum_bytes(data));
                    }
                    Op::Convert { value } if program.class(results[0]) == Class::Natural => {
                        constants[results[0].index()] = constants[value.index()];
                    }
                    Op::Compare {
                        relation,
                        left,
                        right,
                    } => {
                        comparisons[results[0].index()] =
                            Some(Comparison::new(relation, left, right));
                        loaded[results[0].index()] = Some(1);
                    }
                    Op::Load { width, .. } => loaded[results[0].index()] = loaded_max(width),
                    _ => {}
                }
            }
        }
        Self {
            constants,
            comparisons,
            loaded,
        }
    }
}

fn natural_word(bytes: &[u8]) -> Option<u64> {
    let mut word = [0; 8];
    word.get_mut(..bytes.len())?.copy_from_slice(bytes);
    Some(u64::from_le_bytes(word))
}

const fn loaded_max(width: Width) -> Option<u64> {
    match width {
        Width::Byte => Some(0xff),
        Width::Bits16 => Some(0xffff),
        Width::Bits32 => Some(0xffff_ffff),
        Width::Bits64 | Width::Word => None,
    }
}

#[derive(Clone, Copy)]
struct UpperBound {
    value: ValueId,
    high: u64,
}

struct Walk<'a> {
    program: &'a Program,
    definitions: super::definitions::Definitions<'a>,
    guards: Guards,
    /// The greatest each value can be, along the path being walked.
    bounds: Vec<UpperBound>,
    whole: Vec<bool>,
    /// The greatest each branch's result can be, from what its arms answer.
    highs: Vec<Option<u64>>,
    /// The greatest each loop parameter can be, from how it counts.
    params: Vec<Option<u64>>,
    /// The values not zero along the path being walked, by the arms and
    /// loops it is in.
    nonzero: Vec<ValueId>,
    /// Whether each division's divisor is not zero where it divides.
    divisors: Vec<bool>,
}

/// The most a counter beside a count down is narrowed to: a byte, on a
/// machine whose word is at most twice that. Such a machine counts in a
/// byte register for less than in a word; a wider bound, or a wider
/// machine, gains nothing but a conversion on every round.
const PAIRED_MOST: u64 = 0xFF;
const PAIRED_WORD_BITS: u16 = 16;

/// How a continue edge passes on a loop parameter.
enum Step {
    /// Itself less one, where it is not zero.
    Down,
    /// Itself plus one, where it is below a value at most this.
    Up(u64),
}

/// A continue edge of a loop: the arms it lies in, each as the condition
/// and whether it held, and the values it passes on.
struct Edge {
    path: Vec<(ValueId, bool)>,
    values: Range,
}

/// Each continue edge in `region` that goes back to the loop whose body it
/// is, not those of a loop within it.
fn continues(
    program: &Program,
    region: RegionId,
    path: &mut Vec<(ValueId, bool)>,
    edges: &mut Vec<Edge>,
) {
    for (op, _) in program.walk(region) {
        if let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        {
            for (arm, held) in [(then_region, true), (else_region, false)] {
                path.push((condition, held));
                continues(program, arm, path, edges);
                path.pop();
            }
        }
    }
    if let Some(terminator) = program.region(region).terminator
        && terminator.exit == Exit::Continue
    {
        edges.push(Edge {
            path: path.clone(),
            values: terminator.values,
        });
    }
}

impl Walk<'_> {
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
                    let [then_bound, else_bound] = self.arm_bounds(condition);
                    let [then_nonzero, else_nonzero] = self.arm_nonzero(condition);
                    let answers = [
                        self.region_under(then_region, then_bound, then_nonzero),
                        self.region_under(else_region, else_bound, else_nonzero),
                    ];
                    for (at, &result) in results.iter().enumerate() {
                        // An arm that leaves some other way answers nothing.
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
        let depth = self.nonzero.len();
        let nonzero = self.nonzero_params(initial, body);
        self.nonzero.extend(nonzero);
        self.region(body);
        self.nonzero.truncate(depth);
    }

    /// The parameters of the loop with body `body` that are never zero: each
    /// starts at a value not zero, and every continue edge passes on itself
    /// or a value not zero where the edge is taken.
    fn nonzero_params(&self, initial: Range, body: RegionId) -> Vec<ValueId> {
        let program = self.program;
        let mut edges = Vec::new();
        continues(program, body, &mut Vec::new(), &mut edges);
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
                            || edge
                                .path
                                .iter()
                                .any(|&(condition, held)| self.nonzero(passed, condition, held))
                    })
            })
            .map(|(_, (&param, _))| param)
            .collect()
    }

    /// Bound each parameter of the loop with body `body` that a rule of
    /// [`param_highs`] recognizes.
    fn bound_params(&mut self, initial: Range, body: RegionId) {
        let program = self.program;
        let mut edges = Vec::new();
        continues(program, body, &mut Vec::new(), &mut edges);
        if edges.is_empty() {
            return;
        }
        let params = program.values(program.region(body).params);
        let starts = program.values(initial);
        let mut down = Vec::new();
        for (at, (&param, &start)) in params.iter().zip(starts).enumerate() {
            // One every edge passes on as itself from a constant is that
            // constant throughout, which no class needs to say.
            if self.guards.constants[start.index()].is_some()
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

    /// Bound each parameter of the loop with body `body` that every edge
    /// in `edges` passes on as itself plus one, beside a count down to
    /// zero from at most `left`. The two keep their sum, so the first is at
    /// most where it starts plus `left`.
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

    /// Whether every edge in `edges` passes on `param`, the parameter at
    /// `at`, as itself `op` one.
    fn every_edge(&self, edges: &[Edge], param: ValueId, at: usize, op: Binary) -> bool {
        let one = |value: ValueId| self.guards.constants[value.index()] == Some(1);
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

    /// Whether `value` is not zero on the path walked.
    fn is_nonzero(&self, value: ValueId) -> bool {
        self.nonzero.contains(&value)
            || self.guards.constants[value.index()].is_some_and(|number| number != 0)
            || self
                .program
                .class(value)
                .facts()
                .is_some_and(|facts| facts.low > 0)
    }

    /// The value not zero in each arm of an `if` on `condition`: under
    /// `v == 0`, `v` where it does not hold, and under `c < v`, `v` where
    /// it does.
    fn arm_nonzero(&self, condition: ValueId) -> [Option<ValueId>; 2] {
        let zero = |value: ValueId| self.guards.constants[value.index()] == Some(0);
        match self.guards.comparisons[condition.index()] {
            Some(Comparison {
                relation: Relation::Equal,
                left,
                right,
            }) if zero(right) => [None, Some(left)],
            Some(Comparison {
                relation: Relation::Equal,
                left,
                right,
            }) if zero(left) => [None, Some(right)],
            Some(Comparison {
                relation: Relation::Less,
                right,
                ..
            }) => [Some(right), None],
            _ => [None, None],
        }
    }

    /// How `passed`, on a continue edge under `path`, steps `param`.
    ///
    /// One passed on as itself stays where it starts. One passed on as
    /// itself less one stays at or above zero where it is
    /// not zero there, or where it starts other than zero and is passed on
    /// only where what it passes is not zero.
    fn step(
        &self,
        param: ValueId,
        passed: ValueId,
        path: &[(ValueId, bool)],
        started_nonzero: bool,
    ) -> Option<Step> {
        if passed == param {
            return Some(Step::Down);
        }
        let Some(Op::Binary { op, left, right }) = self.definitions.op(passed) else {
            return None;
        };
        let one = |value: ValueId| self.guards.constants[value.index()] == Some(1);
        match op {
            Binary::Sub if left == param && one(right) => path
                .iter()
                .any(|&(condition, held)| {
                    self.nonzero(param, condition, held)
                        || (started_nonzero && self.nonzero(passed, condition, held))
                })
                .then_some(Step::Down),
            Binary::Add if (left == param && one(right)) || (right == param && one(left)) => {
                path.iter().find_map(|&(condition, held)| {
                    let comparison = self.guards.comparisons[condition.index()]?;
                    (held && comparison.relation == Relation::Less && comparison.left == param)
                        .then(|| self.high(comparison.right))
                        .flatten()
                        .map(Step::Up)
                })
            }
            _ => None,
        }
    }

    /// Whether `param` is not zero where `condition` is `held`.
    fn nonzero(&self, param: ValueId, condition: ValueId, held: bool) -> bool {
        let Some(comparison) = self.guards.comparisons[condition.index()] else {
            return false;
        };
        let zero = |value: ValueId| self.guards.constants[value.index()] == Some(0);
        match comparison.relation {
            Relation::Equal => {
                !held
                    && ((comparison.left == param && zero(comparison.right))
                        || (comparison.right == param && zero(comparison.left)))
            }
            Relation::Less => held && comparison.right == param,
            Relation::FloatNotAbove(_) => false,
        }
    }

    /// Walk an arm under `bound`, and say the greatest each value it yields
    /// can be, if it yields.
    fn region_under(
        &mut self,
        region: RegionId,
        bound: Option<UpperBound>,
        nonzero: Option<ValueId>,
    ) -> Option<Vec<Option<u64>>> {
        let depth = self.bounds.len();
        let nonzero_depth = self.nonzero.len();
        self.bounds.extend(bound);
        self.nonzero.extend(nonzero);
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
        self.bounds.truncate(depth);
        self.nonzero.truncate(nonzero_depth);
        answers
    }

    /// The greatest `value` can be on the path walked, if anything says.
    fn high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, false)
    }

    /// The greatest a loop's first value can be, which may also be a sum or
    /// a difference bounded one step from its operands.
    fn start_high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, true)
    }

    /// The greatest `value` can be, and where `steps`, also as a sum or a
    /// difference bounded one step from its operands, never by walking back
    /// through the sums they come from.
    fn high_stepping(&self, value: ValueId, steps: bool) -> Option<u64> {
        let declared = self
            .program
            .class(value)
            .facts()
            .and_then(|facts| facts.high);
        self.bounds
            .iter()
            .filter(|bound| bound.value == value)
            .map(|bound| bound.high)
            .chain(declared)
            .chain(self.guards.loaded[value.index()])
            .chain(self.guards.constants[value.index()])
            .chain(self.highs[value.index()])
            .chain(self.params[value.index()])
            .chain(self.converted(value, steps))
            .chain(steps.then(|| self.stepped(value)).flatten())
            .min()
    }

    /// The greatest a sum or a difference can be: a sum of two values with
    /// bounds whose total no word overflows is at most that total, and one
    /// less than a value not zero on the path is one less than it.
    fn stepped(&self, value: ValueId) -> Option<u64> {
        let Some(Op::Binary { op, left, right }) = self.definitions.op(value) else {
            return None;
        };
        match op {
            Binary::Add => self
                .high_stepping(left, false)?
                .checked_add(self.high_stepping(right, false)?)
                .filter(|&total| u16::try_from(total).is_ok()),
            Binary::Sub
                if self.guards.constants[right.index()] == Some(1) && self.is_nonzero(left) =>
            {
                self.high_stepping(left, false)?.checked_sub(1)
            }
            _ => None,
        }
    }

    /// The greatest the value `value` converts can be: a conversion takes
    /// nothing on.
    fn converted(&self, value: ValueId, steps: bool) -> Option<u64> {
        match self.definitions.op(value) {
            Some(Op::Convert { value: source }) => self.high_stepping(source, steps),
            _ => None,
        }
    }

    /// What each arm of an `if` on `condition` knows about a value: under
    /// `v < c`, `v` is at most one below `c` where it holds, and under
    /// `c < v`, at most `c` where it does not. A comparison found equal to
    /// zero does not hold.
    fn arm_bounds(&self, condition: ValueId) -> [Option<UpperBound>; 2] {
        let Some(Comparison {
            relation,
            left,
            right,
        }) = self.guards.comparisons[condition.index()]
        else {
            return [None, None];
        };
        match relation {
            Relation::Less => {}
            Relation::Equal if self.guards.constants[right.index()] == Some(0) => {
                let [holds, fails] = self.arm_bounds(left);
                return [fails, holds];
            }
            _ => return [None, None],
        }
        let under = self.guards.constants[right.index()]
            .and_then(|limit| limit.checked_sub(1))
            .map(|high| UpperBound { value: left, high });
        let over =
            self.guards.constants[left.index()].map(|high| UpperBound { value: right, high });
        [under, over]
    }

    /// Whether `value` is below what `class` keeps, on the path walked.
    fn below(&self, value: ValueId, class: Class) -> bool {
        let Some(kept) = class.width() else {
            return false;
        };
        let declared = self
            .program
            .class(value)
            .facts()
            .and_then(|facts| facts.high);
        let high = self
            .bounds
            .iter()
            .filter(|bound| bound.value == value)
            .map(|bound| bound.high)
            .chain(declared)
            .chain(self.guards.loaded[value.index()])
            .min();
        high.is_some_and(|high| kept >= 64 || high >> kept == 0)
    }
}

/// Fast arms that check a natural and immediately compute on its payload.
/// A pure scalar arm can stay entirely in registers through its yield.
#[derive(Default)]
pub(super) struct CheckedWords {
    pub(super) limits: BTreeMap<ValueId, u64>,
    pub(super) unbox: BTreeSet<ValueId>,
    pub(super) immediate_arms: BTreeMap<RegionId, ValueId>,
    /// Each natural a branch found below a number less than half a word,
    /// with the arm that found it and each region inside that arm: there
    /// it is never an object, so a claim of it is nothing.
    small_within: BTreeSet<(RegionId, ValueId)>,
}

impl CheckedWords {
    pub(super) fn of(p: &Program, bits: u16) -> Self {
        let mut plan = Self::default();
        let guards = Guards::of(p);
        for op in &p.ops {
            let Op::If {
                condition,
                then_region,
                ..
            } = *op
            else {
                continue;
            };
            let Some(Comparison {
                relation: Relation::Less,
                left: source,
                right: bound,
            }) = guards.comparisons[condition.index()]
            else {
                continue;
            };
            let Some(limit) = guards.constants[bound.index()] else {
                continue;
            };
            if p.class(source) != Class::Natural
                || !limit.is_power_of_two()
                || limit > super::natural::half(bits)
                || !scalar_arm(p, then_region)
            {
                continue;
            }
            if plan.conversions(p, then_region, source, bits) {
                plan.limits.insert(condition, limit);
                plan.immediate_arms.insert(then_region, source);
            }
        }
        plan.small_within = small_within(p, &guards, bits);
        plan
    }

    fn conversions(&mut self, p: &Program, arm: RegionId, source: ValueId, bits: u16) -> bool {
        let mut found = false;
        for (op, results) in p.walk(arm) {
            if matches!(*op, Op::Convert { value } if value == source)
                && (p.class(results[0]) == Class::Word || p.class(results[0]).width() == Some(bits))
            {
                self.unbox.insert(results[0]);
                found = true;
            }
        }
        found
    }

    pub(super) fn is_immediate_claim(&self, region: RegionId, op: Op) -> bool {
        matches!(op, Op::Claim { value } | Op::Release { value }
            if self.immediate_arms.get(&region) == Some(&value)
                || self.small_within.contains(&(region, value)))
    }
}

/// Each natural that a branch found less than a number below half a word,
/// a constant or a conversion of a class that holds no more, paired with
/// the arm where it was found so and with each region inside that arm.
fn small_within(p: &Program, guards: &Guards, bits: u16) -> BTreeSet<(RegionId, ValueId)> {
    let half = super::natural::half(bits);
    let mut bounded = vec![false; p.values_count()];
    let mut found = BTreeSet::new();
    for function in p.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for (op, results) in p.walk_within(body) {
            match *op {
                Op::Convert { value } if p.class(results[0]) == Class::Natural => {
                    bounded[results[0].index()] = p
                        .class(value)
                        .facts()
                        .and_then(|facts| facts.high)
                        .is_some_and(|high| high <= half);
                }
                Op::If {
                    condition,
                    then_region,
                    ..
                } => {
                    let Some(Comparison {
                        relation: Relation::Less,
                        left,
                        right,
                    }) = guards.comparisons[condition.index()]
                    else {
                        continue;
                    };
                    let small = bounded[right.index()]
                        || guards.constants[right.index()].is_some_and(|limit| limit <= half);
                    if small && p.class(left) == Class::Natural {
                        found.extend(regions_within(p, then_region).map(|region| (region, left)));
                    }
                }
                _ => {}
            }
        }
    }
    found
}

/// `region` and every region inside it.
fn regions_within(p: &Program, region: RegionId) -> impl Iterator<Item = RegionId> + '_ {
    std::iter::once(region).chain(p.walk_within(region).flat_map(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => vec![then_region, else_region],
        Op::Loop { body, .. } => vec![body],
        _ => Vec::new(),
    }))
}

/// Only inspect straight-line scalar computations and inert scalar calls.
/// Heap and control operations can dominate longer arms and change layout.
fn scalar_arm(p: &Program, region: RegionId) -> bool {
    p.walk(region).all(|(op, results)| {
        let scalar = matches!(
            op,
            Op::Claim { .. }
                | Op::Release { .. }
                | Op::Constant { .. }
                | Op::Convert { .. }
                | Op::Binary { .. }
                | Op::Float { .. }
                | Op::Count { .. }
                | Op::Truncate { .. }
                | Op::Shift { .. }
                | Op::Compare { .. }
        ) || matches!(*op, Op::Call { function, .. }
            if p.function(function).contract.effects == super::Effects::Inert);
        scalar
            && results
                .iter()
                .all(|&v| matches!(p.class(v), Class::Word | Class::Bounded(_)))
    })
}
