//! Stop a program that reads the length of two lists joined, where the
//! length is more than a list may have.
//!
//! Building a list that long fails, so a length read after building it is
//! never too long. Where only the length is read, nothing is built: the
//! length is a sum, which could wrap. This checks each such sum. It runs
//! before anything folds a sum of known lengths.

use rustc_hash::FxHashSet as HashSet;

use super::liveness::Live;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, FunctionId, Op, Program, Relation, ValueId};

/// `source` with each length of an unbuilt join checked against `most`, the
/// most elements a list may have, or `None` where every one is known to fit.
#[must_use]
pub(super) fn limit_lengths(source: &Program, most: u64) -> Option<Program> {
    let sums = unlimited_sums(source, most);
    if sums.is_empty() {
        return None;
    }
    let mut declared = source.clone();
    let fail = super::lower::out_of_room(&mut declared);
    Some(rewrite::rebuild(&declared, &mut Limit { sums, most, fail }))
}

/// The sums read as the length of a join nothing else reads, but for those
/// whose bounds say they fit.
fn unlimited_sums(source: &Program, most: u64) -> HashSet<ValueId> {
    let is_join = |op: &Op| matches!(op, Op::BufferPrepend { .. } | Op::BufferExtend { .. });
    if !source.ops.iter().any(is_join) {
        return HashSet::default();
    }
    let live = Live::of(source);
    let mut joined = HashSet::default();
    let mut sums = HashSet::default();
    for region in source.regions.ids().filter(|&id| live.reaches(id)) {
        for at in source.region(region).ops.range() {
            let is_needed = live.needs(at);
            match source.ops[at] {
                Op::BufferPrepend { operands, .. } | Op::BufferExtend { operands, .. }
                    if !is_needed =>
                {
                    let &[_, _, first, _, _, second] = source.values(operands) else {
                        unreachable!("a join is of two lists");
                    };
                    joined.insert([first, second]);
                }
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                } if is_needed
                    && (joined.contains(&[left, right]) || joined.contains(&[right, left]))
                    && longest(source, left, most).saturating_add(longest(source, right, most))
                        > most =>
                {
                    sums.insert(source.values(source.results[at])[0]);
                }
                _ => {}
            }
        }
    }
    sums
}

fn longest(source: &Program, length: ValueId, most: u64) -> u64 {
    let bounds = source.class(length).facts();
    bounds.and_then(|bounds| bounds.high).unwrap_or(most)
}

struct Limit {
    sums: HashSet<ValueId>,
    most: u64,
    fail: FunctionId,
}

impl Pass for Limit {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Binary { left, right, .. } = op
            && self.sums.contains(&results[0])
        {
            let most = b.constant(Class::Word, self.most);
            let room = b.binary_at(Class::Word, Binary::Sub, most, rebuild.value(left));
            let is_longer = b.compare(Relation::Less, room, rebuild.value(right));
            b.fail_if(is_longer, self.fail);
        }
        false
    }
}
