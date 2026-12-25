//! Facts about values that hold only where an operation reads them.
//!
//! A value's class limits it everywhere. Inside `if v < 4`, `v` is also below
//! 4, so converting it to two bits there loses nothing. The class cannot say
//! so, because the code after the `if` reads the same value. One walk over the
//! program finds these facts for every target.

use super::model::{Exit, Range};
use super::{Binary, Class, Op, Program, RegionId, Relation, ValueId, Width, model::Comparison};

/// What [`ValueFacts::of`] proves about the values of a program.
#[derive(Clone, Debug)]
pub struct ValueFacts {
    /// Whether each conversion keeps the whole number it converts.
    lossless: Vec<bool>,
    /// Whether each division or remainder has a divisor other than zero.
    nonzero_divisors: Vec<bool>,
    /// The largest that each branch result and loop parameter can be.
    most: Vec<Option<u64>>,
}

impl ValueFacts {
    /// Reads each region of `program` once, and the arms inside each loop
    /// once more to find the edges that continue it.
    #[must_use]
    pub fn of(program: &Program) -> Self {
        let count = program.values_count();
        let mut walk = Walk {
            program,
            definitions: program.definitions(),
            path: Vec::new(),
            nonzero: vec![false; count],
            facts: Self {
                lossless: vec![false; count],
                nonzero_divisors: vec![false; count],
                most: vec![None; count],
            },
        };
        for body in program.functions().iter().filter_map(super::Function::body) {
            walk.region(body);
        }
        walk.facts
    }

    /// Whether `converted` is a conversion that never loses bits, so that a
    /// target can read the original value in its place.
    ///
    /// The proof is the class of the original value, the width of the load
    /// that read it, the branches around the conversion, or a proof that the
    /// source program already had.
    #[must_use]
    pub fn is_lossless(&self, converted: ValueId) -> bool {
        self.lossless[converted.index()]
    }

    /// Whether `result` is a quotient or remainder whose divisor cannot be
    /// zero, so that a target need not test the divisor first.
    ///
    /// The divisor is then a constant other than zero, a value whose class
    /// excludes zero, a value that a branch around the division tested, or a
    /// loop parameter that is never zero. A value that a target adds itself has
    /// no facts, and its divisor may be zero.
    #[must_use]
    pub fn divides_by_nonzero(&self, result: ValueId) -> bool {
        self.nonzero_divisors.get(result.index()) == Some(&true)
    }

    /// The largest that `value` can be, if it is a branch result or a loop
    /// parameter and something bounds it. A branch such as
    /// `if v < 9 then v else 0` is at most 8. The rules for loop parameters
    /// are on [`Walk::bound_params`].
    #[must_use]
    pub(super) fn most(&self, value: ValueId) -> Option<u64> {
        self.most[value.index()]
    }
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
    /// The loop parameters that are never zero.
    nonzero: Vec<bool>,
    facts: ValueFacts,
}

/// The largest bound given to a counter that goes up while another goes down.
///
/// A machine with a word of at most 16 bits counts more cheaply in a byte
/// register than in a word. With a wider bound or on a wider machine, the
/// narrower class would only add a conversion to each iteration.
const PAIRED_MOST: u64 = 0xFF;
const PAIRED_WORD_BITS: u16 = 16;

/// Whether a bound may come from the operands of a sum.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sums {
    Read,
    Skipped,
}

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
                    self.facts.lossless[results[0].index()] =
                        self.program.fitted.contains(&results[0])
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
                        self.facts.most[result.index()] = answers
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
                } => self.facts.nonzero_divisors[results[0].index()] = self.is_nonzero(right),
                _ => {}
            }
        }
    }

    fn loop_body(&mut self, initial: Range, body: RegionId) {
        let mut edges = Vec::new();
        self.continues(body, &mut Vec::new(), &mut edges);
        self.bound_params(initial, body, &edges);
        for param in self.nonzero_params(initial, body, &edges) {
            self.nonzero[param.index()] = true;
        }
        self.region(body);
    }

    /// Returns the loop parameters that are never zero. Each one starts
    /// nonzero, and every continue edge passes on the parameter itself or a
    /// value that isn't zero on that path.
    fn nonzero_params(&self, initial: Range, body: RegionId, edges: &[Edge]) -> Vec<ValueId> {
        let program = self.program;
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

    /// Bounds each parameter of the loop with body `body` that starts at most
    /// `hi`, if every edge that continues the loop passes it on in one of
    /// these ways:
    ///
    /// - Unchanged, or less one where it is not zero. It stays at most `hi`.
    /// - Less one, where the result is not zero and the parameter did not
    ///   start at zero. It stays at most `hi`.
    /// - Plus one, where it is below a value that is at most `n`. It stays at
    ///   most the larger of `hi` and `n`.
    ///
    /// [`Self::bound_paired`] adds a rule for two parameters. A parameter that
    /// starts at a constant and never changes is skipped, because other passes
    /// replace it with the constant.
    fn bound_params(&mut self, initial: Range, body: RegionId, edges: &[Edge]) {
        let program = self.program;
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
            if most.is_some() && self.every_edge(edges, param, at, Binary::Sub) {
                down.push(start);
            }
            self.facts.most[param.index()] = most;
        }
        if let Some(&left) = down.iter().min() {
            self.bound_paired(initial, body, edges, left);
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
            if self.facts.most(param).is_none()
                && self.every_edge(edges, param, at, Binary::Add)
                && let Some(start) = self.start_high(start)
            {
                self.facts.most[param.index()] = start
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

    /// The largest that `value` can be on the path walked, if anything limits
    /// it. A sum counts only by its class: see [`Self::start_high`].
    fn high(&self, value: ValueId) -> Option<u64> {
        self.high_reading(value, Sums::Skipped)
    }

    /// [`Self::high`], which also bounds a sum, a difference or a mask by its
    /// operands. It never looks inside an operand that is a sum itself, so a
    /// long chain of sums costs no more than one.
    fn start_high(&self, value: ValueId) -> Option<u64> {
        self.high_reading(value, Sums::Read)
    }

    fn high_reading(&self, value: ValueId, sums: Sums) -> Option<u64> {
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
            .chain(self.facts.most(value))
            .chain(self.converted(value, sums))
            .chain(self.bounded_sum(value, sums))
            .min()
    }

    /// The largest that a sum, a difference or a mask can be, from the largest
    /// that its operands can be:
    ///
    /// - `x + y` is at most the two together, if that total fits its class.
    /// - `x - 1` is one less than the most `x` can be, if `x` is not zero.
    /// - `x & y` is at most the smaller of the two.
    fn bounded_sum(&self, value: ValueId, sums: Sums) -> Option<u64> {
        if sums == Sums::Skipped {
            return None;
        }
        let Some(Op::Binary { op, left, right }) = self.definitions.op(value) else {
            return None;
        };
        match op {
            Binary::Add => self
                .high(left)?
                .checked_add(self.high(right)?)
                .filter(|&total| self.holds(value, total)),
            Binary::Sub if self.definitions.number(right) == Some(1) && self.is_nonzero(left) => {
                self.high(left)?.checked_sub(1)
            }
            Binary::And => [left, right]
                .into_iter()
                .filter_map(|side| self.high(side))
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
    fn converted(&self, value: ValueId, sums: Sums) -> Option<u64> {
        match self.definitions.op(value) {
            Some(Op::Convert { value: source }) => self.high_reading(source, sums),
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
