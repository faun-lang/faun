//! Carry the last few results of a fixed-width recurrence in a loop.
//!
//! After unfolding, a function may ask for the same earlier term along
//! several paths, each behind different tests. For instance, taking steps
//! of one and three reaches the same index as taking three and one.
//!
//! Here the width and wrapping of each operation are known. Follow the
//! path for large enough indices symbolically. Its comparisons give the
//! first index for which the path holds. Evaluate every smaller index in
//! order, accepting only arithmetic and calls whose results are already
//! known. This proves termination and the absence of effects even for
//! terms which a particular invocation would have skipped.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, FunctionId, Op, Program, RegionId, Relation, ValueId};

/// Bound the number of live terms and the work spent finding their seeds.
const HISTORY: u64 = 12;
const SCALAR: Class = Class::fixed(64);

pub(super) fn carry(source: &Program) -> Option<Program> {
    if source.word().bits() != 64 {
        return None;
    }
    let mut found = HashMap::default();
    for (id, function) in source.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        let &[input] = source.params(body) else {
            continue;
        };
        if source.class(input) != SCALAR {
            continue;
        }
        let Some((Op::If { .. }, &[result])) = source.walk(body).next_back() else {
            continue;
        };
        let Some(end) = source.region(body).terminator else {
            continue;
        };
        if end.exit != Exit::Return
            || source.values(end.values) != [result]
            || source.class(result) != SCALAR
        {
            continue;
        }
        if let Some(plan) = Plan::of(source, id, body, input) {
            found.insert(result, plan);
        }
    }
    (!found.is_empty()).then(|| rewrite::rebuild(source, &mut Carry(found)))
}

#[derive(Clone, Copy)]
enum Term {
    Number(u64),
    /// The index of the current round minus this distance.
    Index(u64),
    Earlier(usize),
    Computed(usize),
}

#[derive(Default)]
struct Step {
    first: u64,
    calls: usize,
    depth: usize,
    expressions: Vec<(Binary, Term, Term)>,
}

struct Plan {
    input: ValueId,
    seeds: Vec<u64>,
    step: Step,
    answer: Term,
}

impl Plan {
    fn of(source: &Program, id: FunctionId, body: RegionId, input: ValueId) -> Option<Self> {
        let mut scan = Scan {
            source,
            id,
            known: HashMap::default(),
            seeds: Vec::new(),
            step: Step::default(),
        };
        scan.known.insert(input, Term::Index(0));
        let answer = scan.region(body, Exit::Return)?;
        // A single chain has no overlapping subproblems.
        if scan.step.calls < 2 || scan.step.first > HISTORY {
            return None;
        }
        let limit = scan.step.sum_depth_limit(answer);
        for index in 0..scan.step.first + u64::try_from(limit).ok()? {
            scan.known.insert(input, Term::Number(index));
            let Term::Number(value) = scan.region(body, Exit::Return)? else {
                return None;
            };
            scan.seeds.push(value);
        }
        let (step, answer) = scan
            .step
            .shorter_sum(&scan.seeds, limit)
            .unwrap_or((scan.step, answer));
        scan.seeds.truncate(usize::try_from(step.first).ok()?);
        Some(Self {
            input,
            seeds: scan.seeds,
            step,
            answer,
        })
    }
}

impl Step {
    /// Unfolding a sum once at least doubles its longest distance. Look
    /// for the shorter sum only when every operand is an earlier result
    /// or a sum of them. A constant or the index would break the proof.
    fn sum_depth_limit(&self, answer: Term) -> usize {
        let summand = |t| matches!(t, Term::Earlier(_) | Term::Computed(_));
        if self.depth >= 4
            && matches!(answer, Term::Computed(_))
            && self
                .expressions
                .iter()
                .all(|&(op, a, b)| op == Binary::Add && summand(a) && summand(b))
        {
            (self.depth / 2).min(6)
        } else {
            0
        }
    }

    /// Try each subset of the last few results, at most six of them.
    /// For a candidate of depth k, check the seeds and at least k more
    /// results. From then on every term in the candidate follows the
    /// original rule. Expanding each and regrouping the wrapping sums
    /// gives the original rule applied to earlier candidate sums. Those
    /// equal the earlier results by induction.
    fn shorter_sum(&self, values: &[u64], limit: usize) -> Option<(Self, Term)> {
        for mask in 1_usize..1 << limit {
            let count = usize::try_from(mask.count_ones()).ok()?;
            if count < 2 || count > self.expressions.len() {
                continue;
            }
            let distances = (1..=limit).filter(|d| mask & (1 << (d - 1)) != 0);
            let depth = distances.clone().next_back()?;
            if !(depth..values.len()).all(|n| {
                distances
                    .clone()
                    .fold(0_u64, |sum, d| sum.wrapping_add(values[n - d]))
                    == values[n]
            }) {
                continue;
            }
            let mut expressions = Vec::new();
            let answer = distances.map(Term::Earlier).reduce(|a, b| {
                expressions.push((Binary::Add, a, b));
                Term::Computed(expressions.len() - 1)
            })?;
            let step = Self {
                first: u64::try_from(depth).ok()?,
                calls: count,
                depth,
                expressions,
            };
            return Some((step, answer));
        }
        None
    }
}

struct Scan<'a> {
    source: &'a Program,
    id: FunctionId,
    known: HashMap<ValueId, Term>,
    seeds: Vec<u64>,
    step: Step,
}

impl Scan<'_> {
    fn region(&mut self, region: RegionId, exit: Exit) -> Option<Term> {
        let source = self.source;
        for (&op, results) in source.walk(region) {
            let &[out] = results else { return None };
            let term = match op {
                Op::Constant { value } => Term::Number(value),
                Op::Compare {
                    relation: Relation::Less,
                    left,
                    right,
                } => self.less(self.known[&left], self.known[&right])?,
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let Term::Number(test) = self.known[&condition] else {
                        return None;
                    };
                    let taken = if test == 0 { else_region } else { then_region };
                    self.region(taken, Exit::Yield)?
                }
                Op::Call { function, args, .. } if function == self.id => {
                    let &[arg] = source.values(args) else {
                        return None;
                    };
                    self.call(self.known[&arg])?
                }
                Op::Binary { op, left, right } if source.class(out) == SCALAR => {
                    self.binary(op, self.known[&left], self.known[&right])?
                }
                _ => return None,
            };
            self.known.insert(out, term);
        }
        let end = source.region(region).terminator?;
        let &[result] = source.values(end.values) else {
            return None;
        };
        (end.exit == exit).then(|| self.known[&result])
    }

    fn less(&mut self, left: Term, right: Term) -> Option<Term> {
        let Term::Number(limit) = right else {
            return None;
        };
        match left {
            Term::Number(n) => Some(Term::Number(u64::from(n < limit))),
            Term::Index(d) => {
                // Once n >= d + limit, n - d cannot be below limit.
                self.step.first = self.step.first.max(d.checked_add(limit)?);
                Some(Term::Number(0))
            }
            _ => None,
        }
    }

    fn call(&mut self, arg: Term) -> Option<Term> {
        match arg {
            Term::Number(n) => self
                .seeds
                .get(usize::try_from(n).ok()?)
                .copied()
                .map(Term::Number),
            Term::Index(d) if (1..=HISTORY).contains(&d) => {
                self.step.first = self.step.first.max(d);
                let distance = usize::try_from(d).ok()?;
                self.step.depth = self.step.depth.max(distance);
                self.step.calls += 1;
                Some(Term::Earlier(distance))
            }
            _ => None,
        }
    }

    fn binary(&mut self, op: Binary, left: Term, right: Term) -> Option<Term> {
        use Term::{Index, Number};
        if let (Number(a), Number(b)) = (left, right) {
            let value = match op {
                Binary::Add => a.wrapping_add(b),
                Binary::Sub => a.wrapping_sub(b),
                Binary::Mul => a.wrapping_mul(b),
                Binary::Xor => a ^ b,
                Binary::And => a & b,
                Binary::Or => a | b,
                _ => return None,
            };
            return Some(Number(value));
        }
        match (op, left, right) {
            (Binary::Add, Index(_), Number(0)) => Some(left),
            (Binary::Sub, Index(d), Number(by)) => {
                let distance = d.checked_add(by)?;
                self.step.first = self.step.first.max(distance);
                Some(Index(distance))
            }
            (
                Binary::Add | Binary::Sub | Binary::Mul | Binary::Xor | Binary::And | Binary::Or,
                _,
                _,
            ) => {
                let slot = self.step.expressions.len();
                self.step.expressions.push((op, left, right));
                Some(Term::Computed(slot))
            }
            _ => None,
        }
    }
}

struct Carry(HashMap<ValueId, Plan>);

impl Pass for Carry {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _op: Op, results: &[ValueId]) -> bool {
        let &[result] = results else { return false };
        let Some(plan) = self.0.get(&result) else {
            return false;
        };
        let answer = plan.write(b, rebuild.value(plan.input));
        rebuild.stands_for(result, answer);
        true
    }
}

impl Plan {
    fn write(&self, b: &mut Builder, input: ValueId) -> ValueId {
        let class = SCALAR;
        let first = b.constant(class, self.step.first);
        let small = b.compare(Relation::Less, input, first);
        b.if_(
            small,
            &[class],
            |b| {
                let mut answer = b.constant(class, self.seeds[0]);
                for (i, &seed) in (0_u64..).zip(&self.seeds).skip(1) {
                    let index = b.constant(class, i);
                    let matches = b.compare(Relation::Equal, input, index);
                    let matches = b.convert(Class::fixed(1), matches);
                    let value = b.constant(class, seed);
                    answer = b.select(matches, value, answer);
                }
                b.yield_(&[answer]);
            },
            |b| {
                let mut initial = vec![first];
                for &seed in self.seeds.iter().rev().take(self.step.depth) {
                    initial.push(b.constant(class, seed));
                }
                let values = b.loop_(&initial, &[class], |b, state| {
                    let answer = self.round(b, state);
                    let done = b.compare(Relation::Equal, state[0], input);
                    b.exit_if(done, |b| b.break_(&[answer]));
                    let one = b.constant(class, 1);
                    let next = b.binary(Binary::Add, state[0], one);
                    let mut shifted = vec![next, answer];
                    shifted.extend_from_slice(&state[1..self.step.depth]);
                    b.continue_(&shifted);
                });
                b.yield_(&values);
            },
        )[0]
    }

    fn round(&self, b: &mut Builder, state: &[ValueId]) -> ValueId {
        let read = |b: &mut Builder, computed: &[ValueId], term| match term {
            Term::Number(n) => b.constant(SCALAR, n),
            Term::Index(0) => state[0],
            Term::Index(d) => {
                let offset = b.constant(SCALAR, d);
                b.binary(Binary::Sub, state[0], offset)
            }
            Term::Earlier(d) => state[d],
            Term::Computed(i) => computed[i],
        };
        let mut computed = Vec::new();
        for &(op, left, right) in &self.step.expressions {
            let a = read(b, &computed, left);
            let c = read(b, &computed, right);
            computed.push(b.binary_at(SCALAR, op, a, c));
        }
        read(b, &computed, self.answer)
    }
}
