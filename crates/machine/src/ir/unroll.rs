//! A loop of a few known rounds, written out round by round.
//!
//! A fold over `range(7)` counts in constants: each round's tests of the
//! count are known before the program runs. Writing the rounds out one
//! after another leaves no count, no test and no jump, and lets the passes
//! after this one share and fold what each round worked out from its
//! index: seven reads at seven known offsets from one address.
//!
//! A loop is written out where every test that decides whether it leaves
//! reads only constants in every round, its rounds are at most
//! [`MOST_ROUNDS`], and the rounds together hold at most [`MOST_WRITTEN`]
//! instructions that writing them out does not fold away. One holding
//! another loop is left as it is, and so is one that adds to a buffer.

use rustc_hash::FxHashMap as HashMap;

use super::model::{Exit, Terminator, wrap};
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// The most rounds written out, the last of which only leaves.
const MOST_ROUNDS: usize = 9;

/// The most instructions the rounds of one loop may come to, without the
/// constants and what is worked out from them.
const MOST_WRITTEN: usize = 192;

/// `source` with each loop of a few known rounds written out, if any is.
#[must_use]
pub(super) fn unroll(source: &Program) -> Option<Program> {
    let mut constants = vec![None; source.values_count()];
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Constant { value } = *op {
            constants[source.values(*results)[0].index()] = Some(value);
        }
    }
    let mut rounds = HashMap::default();
    for op in &source.ops {
        if let Op::Loop { initial, body } = *op
            && let Some(taken) = Counted::new(source, &constants).rounds(initial, body)
        {
            rounds.insert(body, taken);
        }
    }
    if rounds.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Unroll { rounds }))
}

/// How a walk of a region ended: by answering its branch, or by leaving
/// the loop's round.
enum Ended {
    Yielded(Terminator),
    Left(Terminator),
}

/// Whether `region` holds a way out of the loop round it is in.
fn leaves(source: &Program, region: RegionId) -> bool {
    source
        .region(region)
        .terminator
        .is_some_and(|terminator| terminator.exit != Exit::Yield)
        || source.walk(region).any(|(op, _)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => leaves(source, then_region) || leaves(source, else_region),
            _ => false,
        })
}

/// Whether `op` adds to a buffer. Room for what a loop adds is found once
/// for the loop, which rounds written out would each ask for again.
const fn grows(op: &Op) -> bool {
    matches!(
        op,
        Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferConcat { .. }
            | Op::BufferReserve { .. }
    )
}

/// The rounds of a loop, worked out from the constants it counts in.
struct Counted<'a> {
    source: &'a Program,
    constants: &'a [Option<u64>],
    /// What this round has worked out as constants.
    round: HashMap<ValueId, u64>,
    /// Which arm each deciding branch of this round took, in order.
    taken: Vec<bool>,
    /// How many instructions the rounds so far leave to run.
    written: usize,
}

impl<'a> Counted<'a> {
    fn new(source: &'a Program, constants: &'a [Option<u64>]) -> Self {
        Self {
            source,
            constants,
            round: HashMap::default(),
            taken: Vec::new(),
            written: 0,
        }
    }

    /// The arms each round takes, where the loop is one to write out.
    fn rounds(mut self, initial: super::Range, body: RegionId) -> Option<Vec<Vec<bool>>> {
        let source = self.source;
        if source
            .walk_within(body)
            .any(|(op, _)| matches!(op, Op::Loop { .. }) || grows(op))
        {
            return None;
        }
        let params = source.values(source.region(body).params);
        let mut passed: Vec<Option<u64>> = source
            .values(initial)
            .iter()
            .map(|&value| self.constants[value.index()])
            .collect();
        let mut rounds = Vec::new();
        loop {
            if rounds.len() == MOST_ROUNDS || self.written > MOST_WRITTEN {
                return None;
            }
            self.enter(params, &passed);
            let Ended::Left(left) = self.walk(body)? else {
                return None;
            };
            rounds.push(std::mem::take(&mut self.taken));
            match left.exit {
                Exit::Break => return (self.written <= MOST_WRITTEN).then_some(rounds),
                Exit::Continue => {
                    passed = source
                        .values(left.values)
                        .iter()
                        .map(|&value| self.known(value))
                        .collect();
                }
                _ => return None,
            }
        }
    }

    /// Start a round whose parameters are passed these constants.
    fn enter(&mut self, params: &[ValueId], passed: &[Option<u64>]) {
        self.round.clear();
        self.taken.clear();
        for (&param, number) in params.iter().zip(passed) {
            if let Some(number) = *number {
                let class = self.source.class(param);
                self.round.insert(param, wrap(class, number));
            }
        }
    }

    /// How many instructions writing `op` out leaves to run.
    fn left_to_run(&self, op: Op) -> usize {
        let within = match op {
            Op::Constant { .. } | Op::Convert { .. } => return 0,
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region]
                .into_iter()
                .flat_map(|arm| self.source.walk(arm))
                .map(|(&op, _)| self.left_to_run(op))
                .sum(),
            _ => 0,
        };
        within + 1
    }

    fn known(&self, value: ValueId) -> Option<u64> {
        self.round
            .get(&value)
            .copied()
            .or_else(|| self.constants[value.index()])
    }

    /// Walk `region` along the arms its deciding branches take, if each
    /// one's test is a constant this round.
    fn walk(&mut self, region: RegionId) -> Option<Ended> {
        let source = self.source;
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } if leaves(source, then_region) || leaves(source, else_region) => {
                    let held = self.known(condition)? != 0;
                    self.taken.push(held);
                    let arm = if held { then_region } else { else_region };
                    let yielded = match self.walk(arm)? {
                        Ended::Yielded(yielded) => yielded,
                        left @ Ended::Left(_) => return Some(left),
                    };
                    for (&result, &value) in results.iter().zip(source.values(yielded.values)) {
                        if let Some(number) = self.known(value) {
                            self.round.insert(result, number);
                        }
                    }
                }
                op => {
                    if let &[result] = results
                        && let Some(number) = self.folded(op, source.class(result))
                    {
                        self.round.insert(result, number);
                    } else {
                        self.written += self.left_to_run(op);
                    }
                }
            }
        }
        let terminator = source.region(region).terminator?;
        Some(if terminator.exit == Exit::Yield {
            Ended::Yielded(terminator)
        } else {
            Ended::Left(terminator)
        })
    }

    /// What `op` answers at `class` where it reads only constants and the
    /// answer is one the class holds without wrapping.
    fn folded(&self, op: Op, class: Class) -> Option<u64> {
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return None;
        }
        let number = match op {
            Op::Convert { value } => self.known(value)?,
            Op::Binary { op, left, right } => {
                let (left, right) = (self.known(left)?, self.known(right)?);
                match op {
                    Binary::Add => left.checked_add(right)?,
                    Binary::Sub => left.checked_sub(right)?,
                    Binary::Monus => left.saturating_sub(right),
                    _ => return None,
                }
            }
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let (left, right) = (self.known(left)?, self.known(right)?);
                u64::from(match relation {
                    Relation::Equal => left == right,
                    Relation::Less => left < right,
                    Relation::FloatNotAbove(_) => return None,
                })
            }
            _ => return None,
        };
        (wrap(class, number) == number).then_some(number)
    }
}

struct Unroll {
    /// The arms each round of a loop takes, by the loop's body.
    rounds: HashMap<RegionId, Vec<Vec<bool>>>,
}

impl Unroll {
    /// Write `region` along the arms in `taken`, and say how it ended.
    fn walk(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        region: RegionId,
        taken: &mut std::slice::Iter<'_, bool>,
    ) -> Ended {
        let source = rebuild.source();
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } if leaves(source, then_region) || leaves(source, else_region) => {
                    let held = *taken.next().expect("a decision for each deciding branch");
                    let arm = if held { then_region } else { else_region };
                    let yielded = match self.walk(rebuild, b, arm, taken) {
                        Ended::Yielded(yielded) => yielded,
                        left @ Ended::Left(_) => return left,
                    };
                    let values = fitted(rebuild, b, yielded, results);
                    rebuild.stand(results, &values);
                }
                op => rebuild.copy(b, op, results, self),
            }
        }
        let terminator = source
            .region(region)
            .terminator
            .expect("a walk the rounds were counted along");
        if terminator.exit == Exit::Yield {
            Ended::Yielded(terminator)
        } else {
            Ended::Left(terminator)
        }
    }
}

/// What `terminator` carries, each value at the class of the old value in
/// `as_old` it becomes.
fn fitted(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    terminator: Terminator,
    as_old: &[ValueId],
) -> Vec<ValueId> {
    rebuild
        .args(terminator.values)
        .into_iter()
        .zip(as_old)
        .map(|(value, &old)| {
            let class = rebuild.source().class(old);
            if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            }
        })
        .collect()
}

impl Pass for Unroll {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(rounds) = self.rounds.remove(&body) else {
            return false;
        };
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        let mut passed: Vec<ValueId> = rebuild
            .args(initial)
            .into_iter()
            .zip(params)
            .map(|(value, &param)| {
                let class = source.class(param);
                if b.class(value) == class {
                    value
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        for taken in &rounds {
            rebuild.stand(params, &passed);
            let Ended::Left(left) = self.walk(rebuild, b, body, &mut taken.iter()) else {
                unreachable!("a round leaves, as it did when counted");
            };
            if left.exit == Exit::Break {
                let values = fitted(rebuild, b, left, results);
                rebuild.stand(results, &values);
            } else {
                passed = fitted(rebuild, b, left, params);
            }
        }
        self.rounds.insert(body, rounds);
        true
    }
}
