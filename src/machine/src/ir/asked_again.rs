//! What follows a branch, written in each of its arms, where it asks the
//! branch's condition again.
//!
//! A recursion that calls itself twice with one count asks before each call
//! whether the count is used up, with work between the two that can itself
//! branch. A path that goes one way at the first goes the same way at the
//! second. With what follows the first written in both of its arms, each
//! path asks once, and an arm that answers constants decides more branches.
//!
//! ```text
//! a = if c then x else f(x)            y = if c then
//! y = if a == 0 then z                       if x == 0 then z else x
//!     else if c then a                     else
//!     else f(a)                              a = f(x)
//!                                            if a == 0 then z else f(a)
//! ```
//!
//! What the program does is the same in the same order. Branches on one
//! condition with little between them are [merged](super::merge_ifs) before
//! this, which writes less twice.

use std::cell::RefCell;

use rustc_hash::FxHashMap as HashMap;

use super::merge_ifs::{Conditions, Test, branch_on};
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Op, Program, RegionId, Terminator, ValueId};

/// The most operations written twice for one branch, constants aside.
const WRITTEN_TWICE: usize = 32;

/// `source` with what follows a branch in both of its arms where that asks
/// its condition again, if anything does, for a word of `word_bits`.
#[must_use]
pub(super) fn asked_again(source: &Program, word_bits: u16) -> Option<Program> {
    let conditions = Conditions::of(source, word_bits);
    let splits: HashMap<_, _> = source
        .regions
        .ids()
        .filter_map(|region| split(source, &conditions, region))
        .collect();
    if splits.is_empty() {
        return None;
    }
    let mut pass = Split {
        splits,
        taken: None,
        written: None,
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// A branch whose arms are to hold all that follows it in its region.
struct Following {
    region: RegionId,
    /// Where in the region what follows starts.
    from: usize,
    /// The first arm of each branch there that asks the same, and whether it
    /// takes that arm where the first branch does.
    again: HashMap<RegionId, bool>,
}

/// A branch that comes back: its condition and its arms.
type Asking = (ValueId, RegionId, RegionId);

/// The last branch of `region` that something after it asks again, by its
/// first arm.
fn split(
    source: &Program,
    conditions: &Conditions<'_>,
    region: RegionId,
) -> Option<(RegionId, Following)> {
    source.region(region).terminator?;
    let mut after = Vec::new();
    let mut left = WRITTEN_TWICE;
    for (at, op) in source.ops(region).iter().enumerate().rev() {
        if let Op::If { then_region, .. } = *op
            && !after.is_empty()
            && let Some(condition) = branch_on(source, op)
        {
            let again = again(conditions, condition, &after);
            if !again.is_empty() {
                let from = at + 1;
                return Some((
                    then_region,
                    Following {
                        region,
                        from,
                        again,
                    },
                ));
            }
        }
        left = left.checked_sub(weigh(source, op, &mut after)?)?;
    }
    None
}

/// Which of `branches` ask what `condition` does, by the first arm of each,
/// and whether that is the one it takes where the condition holds.
fn again(
    conditions: &Conditions<'_>,
    condition: ValueId,
    branches: &[Asking],
) -> HashMap<RegionId, bool> {
    let mut again = HashMap::default();
    for &(tested, then_region, else_region) in branches {
        match conditions.test(condition, tested, else_region) {
            Some(Test::Same) => again.insert(then_region, true),
            Some(Test::Opposite) => again.insert(then_region, false),
            Some(Test::Part(_)) | None => None,
        };
    }
    again
}

/// How many operations `op` is with those it holds, unless it is one to
/// write once, noting each branch among them that comes back.
fn weigh(source: &Program, op: &Op, branches: &mut Vec<Asking>) -> Option<usize> {
    let &Op::If {
        then_region,
        else_region,
        ..
    } = op
    else {
        return match op {
            Op::Loop { .. } | Op::Frame { .. } => None,
            Op::Constant { .. } | Op::BufferEmpty { .. } => Some(0),
            _ => Some(1),
        };
    };
    if let Some(condition) = branch_on(source, op) {
        branches.push((condition, then_region, else_region));
    }
    let mut weight = 1;
    for op in [then_region, else_region]
        .iter()
        .flat_map(|&region| source.ops(region))
    {
        weight += weigh(source, op, branches)?;
        if weight > WRITTEN_TWICE {
            return None;
        }
    }
    Some(weight)
}

struct Split {
    /// Each branch to write so, by its first arm.
    splits: HashMap<RegionId, Following>,
    /// While what follows a branch is written in an arm: the branch's first
    /// arm, and whether that is the arm.
    taken: Option<(RegionId, bool)>,
    /// What the region being written leaves with, once a branch holds the
    /// rest of it.
    written: Option<Vec<ValueId>>,
}

impl Split {
    /// A branch on `condition` and what follows it in each of its `arms`.
    fn split(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let terminator = source.region(self.splits[&arms[0]].region).terminator;
        let left = source.values(terminator.expect("a region that leaves").values);
        let classes = rebuild.classes(left);
        let condition = rebuild.value(condition);
        let pass = RefCell::new(&mut *self);
        let arm = |b: &mut Builder, region| {
            pass.borrow_mut()
                .arm(rebuild, b, (arms[0], region), results);
        };
        let values = b.if_(
            condition,
            &classes,
            |b| arm(b, arms[0]),
            |b| arm(b, arms[1]),
        );
        self.written = Some(values);
    }

    /// The arm of the branch whose first is `first` that `region` is, and
    /// after it what follows the branch, whose results are `answered`.
    fn arm(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        (first, region): (RegionId, RegionId),
        answered: &[ValueId],
    ) {
        let values = self.inlined(rebuild, b, region);
        rebuild.stand(answered, &values);
        let source = rebuild.source();
        let following = &self.splits[&first];
        let (whole, from) = (following.region, following.from);
        let outer = self.taken.replace((first, first == region));
        for (op, results) in source.walk(whole).skip(from) {
            self.write(rebuild, b, *op, results);
        }
        self.taken = outer;
        b.yield_(&left_with(rebuild, whole));
    }

    /// What `region`, written here, leaves with.
    fn inlined(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        region: RegionId,
    ) -> Vec<ValueId> {
        for (op, results) in rebuild.source().walk(region) {
            self.write(rebuild, b, *op, results);
        }
        self.written
            .take()
            .unwrap_or_else(|| left_with(rebuild, region))
    }

    fn write(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) {
        if !self.op(rebuild, b, op, results) {
            rebuild.copy(b, op, results, self);
        }
    }
}

/// What `region` leaves with, as the new program names it.
fn left_with(rebuild: &Rebuild<'_>, region: RegionId) -> Vec<ValueId> {
    let terminator = rebuild.source().region(region).terminator;
    rebuild.args(terminator.expect("a region that leaves").values)
}

impl Pass for Split {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if self.written.is_some() {
            return true;
        }
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        if let Some((first, is_first)) = self.taken {
            let Some(&same) = self.splits[&first].again.get(&then_region) else {
                return false;
            };
            let region = if same == is_first {
                then_region
            } else {
                else_region
            };
            let values = self.inlined(rebuild, b, region);
            rebuild.stand(results, &values);
            return true;
        }
        if !self.splits.contains_key(&then_region) {
            return false;
        }
        let arms = [then_region, else_region];
        self.split(rebuild, b, condition, arms, results);
        true
    }

    fn exit(&mut self, _: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(values) = self.written.take() else {
            return false;
        };
        b.leave_as(terminator, &values);
        true
    }
}
