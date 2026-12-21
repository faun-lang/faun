//! Share guards for adjacent accesses. Use the original definitions and
//! range facts only while inspecting a recognized row.
use super::{Binary, Definitions, Direction, Map, Op, Program, ValueId, floats, high, word_limit};

impl Map {
    pub(super) fn group_reads(&mut self, p: &Program, defs: &Definitions<'_>) {
        // All reads are checked for the same number of input elements.
        // Only the greatest non-wrapping start needs checking per run.
        self.bounds.dedup_by(|(at, end), (prev, limit)| {
            if end != limit {
                return false;
            }
            let (a, offset) = split(p, defs, *at);
            let (b, previous) = split(p, defs, *prev);
            if a != b {
                return false;
            }
            if offset > previous {
                *prev = *at;
            }
            true
        });
        if self.expands || self.paired {
            return;
        }
        // Each equal-stride read excludes destination distances 1..span.
        // Combine only touching or overlapping intervals, even across
        // address zero. No alias assumptions about the buffers are needed.
        self.reads.dedup_by(|(at, _), (first, extra)| {
            let Some(delta) = distance(p, defs, *first, *at) else {
                return false;
            };
            if delta > *extra + floats::BYTES - 1 || delta > u64::MAX - floats::BYTES {
                return false;
            }
            *extra = delta.max(*extra);
            true
        });
    }
}

fn split(p: &Program, defs: &Definitions<'_>, v: ValueId) -> (ValueId, u64) {
    if let Some(Op::Binary {
        op: Binary::Add,
        left,
        right,
    }) = defs.op(v)
    {
        for (base, by) in [(left, right), (right, left)] {
            if let Some(n) = p.constant_value(by)
                && high(p, base)
                    .checked_add(n)
                    .is_some_and(|sum| sum <= word_limit(p.class(v)))
            {
                return (base, n);
            }
        }
    }
    (v, 0)
}

// Peel matching word address operations. The byte distance is modular,
// but the final narrow element offsets must not wrap.
fn distance(p: &Program, defs: &Definitions<'_>, mut a: ValueId, mut b: ValueId) -> Option<u64> {
    // Separate checked loads often convert the same base address
    // to a word in different arms.
    let base_word = |id| match defs.op(id) {
        Some(Op::Convert { value }) if word_limit(p.class(id)) == u64::MAX => value,
        _ => id,
    };
    let mut scale = 1_u64;
    // Bound the work per neighboring pair even for long address chains.
    for _ in 0..8 {
        let (base, first) = split(p, defs, a);
        let (other, next) = split(p, defs, b);
        if base == other {
            return next.checked_sub(first)?.checked_mul(scale);
        }
        if word_limit(p.class(a)) != u64::MAX || word_limit(p.class(b)) != u64::MAX {
            return None;
        }
        let (left, right, shift) = parts(defs.op(a)?)?;
        let (lhs, rhs, by) = parts(defs.op(b)?)?;
        if shift != by {
            return None;
        }
        scale = scale.checked_mul(1_u64.checked_shl(u32::from(by))?)?;
        (a, b) = if right.map(base_word) == rhs.map(base_word) {
            (left, lhs)
        } else if base_word(left) == base_word(lhs) {
            (right?, rhs?)
        } else {
            return None;
        };
    }
    None
}

// (left + optional right) << shift, in word arithmetic.
const fn parts(op: Op) -> Option<(ValueId, Option<ValueId>, u16)> {
    match op {
        Op::Convert { value } => Some((value, None, 0)),
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } => Some((left, Some(right), 0)),
        Op::Shift {
            direction: Direction::Up,
            value,
            by,
        } => Some((value, None, by)),
        _ => None,
    }
}
