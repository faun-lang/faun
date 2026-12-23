//! A natural used only below a small limit can cross a join in 63 bits.
//! The largest inline natural stands for itself and all larger values:
//! none of them can reach the arm reading the number. A bounded unsigned
//! offset preserves that distinction, and the sum fits the full word.
use super::{
    Class, Definitions, HashMap, Op, Program, RegionId, Relation, ValueId, reads,
    truncate::Shortcut,
};
use crate::ir::Binary;
use rustc_hash::FxHashSet;

pub(super) const LARGE: u64 = u64::MAX >> 1;

pub(super) fn find(
    p: &Program,
    defs: &Definitions<'_>,
    shortcuts: &mut HashMap<RegionId, Shortcut>,
) -> FxHashSet<ValueId> {
    let mut sums = FxHashSet::default();
    if shortcuts.is_empty() {
        return sums;
    }
    let uses = p.use_counts();
    for op in &p.ops {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            continue;
        };
        let Some(Op::Compare {
            relation: Relation::Less,
            left,
            right,
        }) = defs.op(condition)
        else {
            continue;
        };

        for (number, limit, arm) in [(left, right, then_region), (right, left, else_region)] {
            if uses[number.index()] == 2
                && p.class(number) == Class::Natural
                && small(p, defs, limit)
                && let Some((first, add)) = origin(p, defs, &uses, number)
                && let Some(shortcut) = shortcuts.get_mut(&first)
                && reads(p, arm, number)
            {
                shortcut.bounded = true;
                if add {
                    sums.insert(number);
                }
            }
        }
    }
    sums
}

fn origin(
    p: &Program,
    defs: &Definitions<'_>,
    uses: &[usize],
    number: ValueId,
) -> Option<(RegionId, bool)> {
    let source = match defs.op(number)? {
        Op::If { then_region, .. } => return Some((then_region, false)),
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } => [(left, right), (right, left)]
            .into_iter()
            .find_map(|(base, delta)| {
                let Op::Convert { value } = defs.op(delta)? else {
                    return None;
                };
                (p.class(value).width()? <= 63 && uses[base.index()] == 1).then_some(base)
            })?,
        _ => return None,
    };
    let Op::If { then_region, .. } = defs.op(source)? else {
        return None;
    };
    Some((then_region, true))
}

fn small(p: &Program, defs: &Definitions<'_>, value: ValueId) -> bool {
    match defs.op(value) {
        Some(Op::Convert { value }) if p.class(value).width().is_some_and(|n| n < 63) => true,
        _ => p.constant_value(value).is_some_and(|n| n < LARGE),
    }
}
