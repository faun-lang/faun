//! What the comparison an arm sits under says about a value.
//!
//! A class says what a value can be anywhere it is read. Under `v < 4`, `v`
//! can be less than its class says, and a conversion of it to two bits
//! there takes nothing off. A class cannot say that, since the same value
//! is read outside the arm too, so each target would have to find it out
//! for itself; this finds it once.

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

/// What taking an arm found: that a comparison holds, or that it fails.
#[derive(Clone, Copy)]
struct Found {
    comparison: Comparison,
    holds: bool,
}

struct Walk<'a> {
    program: &'a Program,
    definitions: super::definitions::Definitions<'a>,
    /// What each arm the walk is in found.
    path: Vec<Found>,
    whole: Vec<bool>,
    /// The greatest each branch's result can be, from what its arms answer.
    highs: Vec<Option<u64>>,
    /// The greatest each loop parameter can be, from how it counts.
    params: Vec<Option<u64>>,
    /// The loop parameters never zero in their loops.
    nonzero: Vec<bool>,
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

/// A continue edge of a loop: what the arms it lies in found, and the
/// values it passes on.
struct Edge {
    path: Vec<Found>,
    values: Range,
}

impl Walk<'_> {
    /// Each continue edge in `region` that goes back to the loop whose body
    /// it is, not those of a loop within it.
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

    /// What is found where `condition` is `held`. Finding a comparison equal
    /// to zero finds that it fails.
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

    /// The greatest `found` says `value` is: under `v < c`, `v` is at most
    /// one below `c`, and where `c < v` fails, at most `c`.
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

    /// Whether `found` says `value` is not zero: `v == 0` fails, or `c < v`
    /// holds.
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
        for param in self.nonzero_params(initial, body) {
            self.nonzero[param.index()] = true;
        }
        self.region(body);
    }

    /// The parameters of the loop with body `body` that are never zero: each
    /// starts at a value not zero, and every continue edge passes on itself
    /// or a value not zero where the edge is taken.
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

    /// Bound each parameter of the loop with body `body` that a rule of
    /// [`param_highs`] recognizes.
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
            // One every edge passes on as itself from a constant is that
            // constant throughout, which no class needs to say.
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

    /// Whether `value` is not zero on the path walked.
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

    /// Walk an arm that `found` something, and say the greatest each value
    /// it yields can be, if it yields.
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

    /// The greatest `value` can be on the path walked, if anything says.
    fn high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, false)
    }

    /// The greatest a loop's first value or what a conversion reads can be,
    /// which may also be a sum, a difference or a mask bounded one step from
    /// its operands.
    fn start_high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, true)
    }

    /// The greatest `value` can be, and where `steps`, also as a sum, a
    /// difference or a mask bounded one step from its operands, never by
    /// walking back through the sums they come from.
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

    /// The greatest a sum, a difference or a mask can be: a sum of two values
    /// with bounds whose total neither its class nor any word overflows is
    /// at most that total, one less than a value not zero on the path is one
    /// less than it, and what two values share is at most either.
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

    /// Whether a sum of `total` is `value` itself, with nothing lost: a word
    /// may be 16 bits.
    fn holds(&self, value: ValueId, total: u64) -> bool {
        let class = self.program.class(value);
        if class.width().is_some() {
            keeps(class, total)
        } else {
            u16::try_from(total).is_ok()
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

    /// The greatest what `value` is read from can hold: a comparison answers
    /// zero or one, and a load narrower than a word reads no more.
    fn read(&self, value: ValueId) -> Option<u64> {
        match self.definitions.op(value)? {
            Op::Compare { .. } => Some(1),
            Op::Load { width, .. } => loaded_max(width),
            _ => None,
        }
    }

    /// Whether `value` is below what `class` keeps, on the path walked.
    fn below(&self, value: ValueId, class: Class) -> bool {
        self.start_high(value)
            .is_some_and(|high| keeps(class, high))
    }
}

/// Whether `class` holds `high`, and so everything below it.
fn keeps(class: Class, high: u64) -> bool {
    class
        .width()
        .is_some_and(|width| width >= 64 || high >> width == 0)
}
