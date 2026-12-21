//! Share guards for adjacent accesses on the active (unclamped) path.
use super::{
    Binary, Direction, HashMap, Map, Op, Program, ValueId, clamps::Limit, floats, high, word_limit,
};

#[derive(Clone, Copy)]
struct Position {
    base: ValueId,
    offset: i64,
    // Word addresses may wrap. Only exact distances order array indices.
    exact: bool,
}

#[derive(Default)]
struct Positions {
    values: HashMap<ValueId, Position>,
    sums: HashMap<(ValueId, ValueId), ValueId>,
    shifts: HashMap<(ValueId, u16), ValueId>,
}

impl Positions {
    fn get(&self, id: ValueId) -> Position {
        self.values.get(&id).copied().unwrap_or(Position {
            base: id,
            offset: 0,
            exact: true,
        })
    }

    fn record(&mut self, p: &Program, op: Op, out: ValueId) -> Option<()> {
        let max = word_limit(p.class(out));
        let position = match op {
            Op::Convert { value } if high(p, value) <= max => self.get(value),
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } => {
                let fits = high(p, left)
                    .checked_add(high(p, right))
                    .is_some_and(|n| n <= max);
                if !fits && max != u64::MAX {
                    return None;
                }
                let mut sum = self.sum(p, left, right, out)?;
                sum.exact &= fits;
                sum
            }
            Op::Shift {
                direction: Direction::Up,
                value,
                by,
            } if by < 63 => {
                let fits = high(p, value) <= max >> by;
                if !fits && max != u64::MAX {
                    return None;
                }
                let pos = self.get(value);
                Position {
                    base: *self.shifts.entry((pos.base, by)).or_insert(out),
                    offset: pos.offset.checked_mul(1_i64 << by)?,
                    exact: pos.exact && fits,
                }
            }
            _ => return None,
        };
        self.values.insert(out, position);
        Some(())
    }

    fn sum(
        &mut self,
        p: &Program,
        left: ValueId,
        right: ValueId,
        out: ValueId,
    ) -> Option<Position> {
        for (base, by) in [(left, right), (right, left)] {
            if let Some(n) = p.constant_value(by) {
                let mut pos = self.get(base);
                pos.offset = pos.offset.checked_add(i64::try_from(n).ok()?)?;
                return Some(pos);
            }
        }
        let a = self.get(left);
        let b = self.get(right);
        Some(Position {
            base: *self.sums.entry((a.base, b.base)).or_insert(out),
            offset: a.offset.checked_add(b.offset)?,
            exact: a.exact && b.exact,
        })
    }

    fn distance(&self, first: ValueId, next: ValueId, ordered: bool) -> Option<i64> {
        let a = self.get(first);
        let b = self.get(next);
        if a.base != b.base || ordered && !(a.exact && b.exact) {
            return None;
        }
        b.offset.checked_sub(a.offset)
    }
}

impl Map {
    pub(super) fn group_reads(&mut self, p: &Program, columns: &HashMap<ValueId, u64>) {
        if self.reads.len() < 2 {
            return;
        }
        let positions = self.positions(p);
        self.group_bounds(&positions, columns);
        self.group_overlap(&positions);
    }

    fn positions(&self, p: &Program) -> Positions {
        let mut positions = Positions::default();
        // Only a lower-edge guard makes saturating subtraction linear.
        let lower: rustc_hash::FxHashSet<_> = self
            .clamps
            .iter()
            .filter_map(|test| match *test {
                Limit::Lower(at, min) => Some((at, min)),
                _ => None,
            })
            .collect();
        for &(op, out) in &self.addresses {
            if let Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } = op
                && lower.contains(&(left, right))
                && let Some(n) = p.constant_value(right)
                && high(p, left).saturating_sub(n) <= word_limit(p.class(out))
                && let Ok(by) = i64::try_from(n)
            {
                let mut pos = positions.get(left);
                if let Some(offset) = pos.offset.checked_sub(by) {
                    pos.offset = offset;
                    positions.values.insert(out, pos);
                }
            } else {
                positions.record(p, op, out);
            }
        }
        positions
    }

    fn group_bounds(&mut self, positions: &Positions, columns: &HashMap<ValueId, u64>) {
        let keep_larger = |at: ValueId, prev: &mut ValueId| {
            let Some(delta) = positions.distance(*prev, at, true) else {
                return false;
            };
            if delta > 0 {
                *prev = at;
            }
            true
        };
        self.bounds
            .dedup_by(|(at, end), (prev, limit)| end == limit && keep_larger(*at, prev));
        // For a common upper edge the largest coordinate leaves the
        // least room. Require both expressions to fit independently
        // of the caps, and keep every lower-edge test.
        self.clamps.dedup_by(|test, earlier| match (test, earlier) {
            (Limit::Upper(at, end), Limit::Upper(prev, limit)) => {
                end == limit
                    && columns.contains_key(at)
                    && columns.contains_key(prev)
                    && keep_larger(*at, prev)
            }
            _ => false,
        });
    }

    fn group_overlap(&mut self, positions: &Positions) {
        // One batch always excludes at least 31 consecutive distances.
        // Never extend a dynamic limit beyond a word.
        let room = if self.expands || self.paired {
            let shift = floats::scale(self.walk.format.unwrap()) + 1;
            let n = self.row_limit.unwrap();
            if n > u64::MAX >> shift {
                return;
            }
            u64::MAX - (n << shift)
        } else {
            u64::MAX - floats::BYTES
        };
        self.reads.dedup_by(|(at, _), (first, extra)| {
            let Some(delta) = positions.distance(*first, *at, false) else {
                return false;
            };
            let gap = delta.unsigned_abs();
            let before = delta < 0;
            let extension = if before {
                gap
            } else {
                gap.saturating_sub(*extra)
            };
            if extension >= floats::BYTES || extension > room - *extra {
                return false;
            }
            if before {
                *first = *at;
            }
            *extra += extension;
            true
        });
    }
}
