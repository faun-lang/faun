//! The domain in which the range solver relates values.
//!
//! It has an interval for each value, and records which of two values is
//! smaller. These are the pentagons of Logozzo and Fähndrich (2010). See
//! docs/ranges.md.

use crate::Bounds;
use crate::packs::PACK;

/// A signed type that can hold the difference of two naturals below `2^64`.
pub(super) type Bound = i128;

pub(super) const INFINITE: Bound = i128::MAX / 8;

/// `x - y <= bound`, for two different values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Constraint {
    pub x: usize,
    pub y: usize,
    pub bound: Bound,
}

impl Constraint {
    pub(super) const fn difference(x: usize, y: usize, bound: Bound) -> Self {
        Self { x, y, bound }
    }

    pub(super) const fn renamed(self, x: usize, y: usize) -> Self {
        Self { x, y, ..self }
    }
}

/// The entry in `signs` for two values whose order isn't known. The sign is -1
/// if `x` is smaller, and 0 if `x` is smaller or equal.
const UNORDERED: i8 = 1;

/// An interval for each value, and an order for each pair.
///
/// An interval is stored as differences with a variable that is always zero.
/// Methods that take a variable use 0 for it, and `n + 1` for value `n`.
#[derive(Clone, Debug)]
pub(super) struct Orders {
    /// For each value, an upper bound of zero minus the value.
    below: Vec<Bound>,
    /// For each value, an upper bound of the value.
    above: Vec<Bound>,
    /// The order of each pair of values, stored in rows by the first value.
    signs: Vec<i8>,
    empty: bool,
    /// The values whose interval may have changed since [`Self::settle`]. This
    /// isn't part of what is known about the values.
    moved: u128,
}

const _: () = assert!(PACK <= 128, "`moved` has a bit for each value of a pack");

impl PartialEq for Orders {
    fn eq(&self, other: &Self) -> bool {
        self.empty == other.empty
            && self.below == other.below
            && self.above == other.above
            && self.signs == other.signs
    }
}

impl Eq for Orders {}

fn sign(bound: Bound) -> i8 {
    i8::from(bound > 0) - i8::from(bound < 0)
}

fn widest(sign: i8) -> Bound {
    if sign >= UNORDERED {
        INFINITE
    } else {
        Bound::from(sign)
    }
}

impl Orders {
    /// The number of variables, including the one that is zero.
    const fn side(&self) -> usize {
        self.below.len() + 1
    }

    const fn place(&self, x: usize, y: usize) -> usize {
        x * self.below.len() + y
    }

    fn between(&self, from: usize, to: usize) -> Bound {
        match (from, to) {
            _ if from == to => 0,
            (0, value) => self.below[value - 1],
            (value, 0) => self.above[value - 1],
            (x, y) => widest(self.signs[self.place(x - 1, y - 1)]),
        }
    }

    /// Records that `value` is at least `-bound`.
    fn raise(&mut self, value: usize, bound: Bound) {
        if bound < self.below[value] {
            self.below[value] = bound;
            self.moved |= Self::bit(value);
        }
    }

    /// Records that `value` is at most `bound`.
    fn lower(&mut self, value: usize, bound: Bound) {
        if bound < self.above[value] {
            self.above[value] = bound;
            self.moved |= Self::bit(value);
        }
    }

    /// Returns the bit of `value` in `moved`, or zero if it has none. Only
    /// packs use `moved`.
    fn bit(value: usize) -> u128 {
        let place = u32::try_from(value).ok();
        place.and_then(|at| 1_u128.checked_shl(at)).unwrap_or(0)
    }

    /// Returns the values whose interval may have changed, in order.
    pub(super) fn moved(&self) -> impl Iterator<Item = usize> + use<> {
        let mut left = self.moved;
        std::iter::from_fn(move || {
            let value = left.trailing_zeros();
            left &= left.wrapping_sub(1);
            (value < u128::BITS).then(|| usize::try_from(value).expect("a place in a pack"))
        })
    }

    pub(super) const fn is_settled(&self) -> bool {
        self.moved == 0
    }

    pub(super) const fn settle(&mut self) {
        self.moved = 0;
    }

    fn sharpen(&mut self, from: usize, to: usize, bound: Bound) -> bool {
        if bound >= self.between(from, to) {
            return !self.empty;
        }
        if self.empty {
            return false;
        }
        let back = self.between(to, from);
        if back < INFINITE && bound + back < 0 {
            self.empty = true;
            return false;
        }
        // There is no negative cycle through `to`, so this change can't shorten
        // a path that starts there. The paths can be read once, before the
        // update.
        let last_zero = self.between(to, 0);
        let count = self.below.len();
        let reached: Vec<(usize, Bound)> = (0..count)
            .map(|value| (value, self.between(to, value + 1)))
            .filter(|&(_, last)| last < INFINITE)
            .collect();
        let first = self.between(0, from);
        if first < INFINITE {
            for &(value, last) in &reached {
                self.raise(value, first + bound + last);
            }
        }
        for source in 0..count {
            let first = self.between(source + 1, from);
            if first >= INFINITE {
                continue;
            }
            if last_zero < INFINITE {
                self.lower(source, first + bound + last_zero);
            }
            let row = &mut self.signs[source * count..][..count];
            for &(value, last) in &reached {
                if value != source {
                    row[value] = row[value].min(sign(first + bound + last));
                }
            }
        }
        true
    }

    /// Adds the interval of a value that isn't related to any other yet, and
    /// the orders with other values that follow from it.
    pub(super) fn introduce(&mut self, value: usize, bounds: Bounds) {
        self.below[value] = -Bound::from(bounds.low);
        if let Some(high) = bounds.high {
            self.above[value] = Bound::from(high);
        }
        self.moved |= Self::bit(value);
        for other in 0..self.below.len() {
            if other == value {
                continue;
            }
            if self.below[other] < INFINITE
                && let Some(high) = bounds.high
            {
                let at = self.place(value, other);
                self.signs[at] = sign(self.below[other] + Bound::from(high));
            }
            if self.above[other] < INFINITE {
                let at = self.place(other, value);
                self.signs[at] = sign(self.above[other] - Bound::from(bounds.low));
            }
        }
    }

    pub(super) fn top(values: usize) -> Self {
        Self {
            below: vec![INFINITE; values],
            above: vec![INFINITE; values],
            signs: vec![UNORDERED; values * values],
            empty: false,
            moved: 0,
        }
    }

    /// Returns an upper bound of `x - y`.
    pub(super) fn get(&self, x: usize, y: usize) -> Bound {
        self.between(x + 1, y + 1)
    }

    pub(super) fn bounds(&self, value: usize) -> Bounds {
        let (lo, hi) = (self.below[value], self.above[value]);
        let low = u64::try_from((-lo).max(0)).unwrap_or(u64::MAX);
        if hi < 0 || hi < Bound::from(low) {
            return Bounds::NOTHING;
        }
        Bounds {
            low,
            high: u64::try_from(hi).ok(),
        }
    }

    pub(super) fn forget(&mut self, value: usize) {
        self.below[value] = INFINITE;
        self.above[value] = INFINITE;
        for other in 0..self.below.len() {
            for at in [self.place(value, other), self.place(other, value)] {
                self.signs[at] = UNORDERED;
            }
        }
    }

    pub(super) fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool {
        if let (Some(least), Some(most)) = (least, most)
            && least == most
            && most.abs() == 1
        {
            // Use the exact difference of one to pass on the order, since
            // `x < y` implies `x + 1 <= y`. Only the resulting orders and
            // intervals are stored.
            return self.sharpen(fresh + 1, from + 1, most)
                && self.sharpen(from + 1, fresh + 1, -least);
        }
        most.is_none_or(|most| self.add(Constraint::difference(fresh, from, most)))
            && least.is_none_or(|least| self.add(Constraint::difference(from, fresh, -least)))
    }

    pub(super) fn add(&mut self, Constraint { x, y, bound }: Constraint) -> bool {
        self.sharpen(x + 1, y + 1, widest(sign(bound)))
    }

    pub(super) fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool {
        let at = variable + 1;
        self.sharpen(0, at, -Bound::from(bounds.low))
            && bounds
                .high
                .is_none_or(|high| self.sharpen(at, 0, Bound::from(high)))
    }

    pub(super) fn add_all(&mut self, constraints: &[Constraint]) -> bool {
        constraints.iter().all(|&constraint| self.add(constraint))
    }

    /// Records an order without deriving what follows from it, which
    /// [`Self::close`] does.
    pub(super) fn assume(&mut self, Constraint { x, y, bound }: Constraint) {
        let at = self.place(x, y);
        self.signs[at] = self.signs[at].min(sign(bound));
    }

    /// Derives everything that follows from what is recorded. The derivation
    /// uses exact differences between values, and only their signs are stored
    /// at the end.
    pub(super) fn close(&mut self) -> bool {
        let side = self.side();
        let mut entries: Vec<Bound> = (0..side * side)
            .map(|at| self.between(at / side, at % side))
            .collect();
        let mut reached = Vec::with_capacity(side);
        for via in 0..side {
            reached.clear();
            let row = entries[via * side..][..side].iter().copied().enumerate();
            reached.extend(row.filter(|&(_, last)| last < INFINITE));
            for row in entries.chunks_exact_mut(side) {
                let first = row[via];
                if first < INFINITE {
                    for &(to, last) in &reached {
                        row[to] = row[to].min(first + last);
                    }
                }
            }
            if (0..side).any(|at| entries[at * side + at] < 0) {
                self.empty = true;
                return false;
            }
        }
        for value in 0..self.below.len() {
            self.raise(value, entries[value + 1]);
            let row = &entries[(value + 1) * side..][..side];
            self.lower(value, row[0]);
            for (other, &bound) in row[1..].iter().enumerate() {
                if other != value {
                    let at = self.place(value, other);
                    self.signs[at] = self.signs[at].min(sign(bound));
                }
            }
        }
        true
    }

    pub(super) fn join(&mut self, other: &Self) {
        if self.empty || other.empty {
            if self.empty {
                self.clone_from(other);
            }
            self.moved = u128::MAX;
            return;
        }
        self.moved |= other.moved;
        let widen = |stored: &mut [Bound], other: &[Bound]| {
            for (stored, other) in stored.iter_mut().zip(other) {
                *stored = (*stored).max(*other);
            }
        };
        widen(&mut self.below, &other.below);
        widen(&mut self.above, &other.above);
        for (stored, other) in self.signs.iter_mut().zip(&other.signs) {
            *stored = (*stored).max(*other);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Constraint, INFINITE, Orders};
    use crate::Bounds;

    /// Three values, the first two below ten. No change is recorded as moved
    /// yet.
    fn settled() -> Orders {
        let mut orders = Orders::top(3);
        for (value, high) in [(0, Some(9)), (1, Some(9)), (2, None)] {
            orders.introduce(value, Bounds { low: 0, high });
        }
        orders.settle();
        orders
    }

    #[test]
    fn names_only_the_values_whose_bounds_moved() {
        let mut orders = settled();
        assert!(orders.add(Constraint::difference(2, 0, 0)));
        assert_eq!(orders.moved().collect::<Vec<_>>(), [2]);
        assert_eq!(orders.bounds(2).high, Some(9));
        orders.settle();
        assert!(orders.add(Constraint::difference(0, 1, -1)));
        assert_eq!(orders.moved().collect::<Vec<_>>(), [0, 1, 2]);
        assert_eq!(orders.get(2, 1), -1);
        assert_eq!(orders.get(1, 2), INFINITE);
    }

    #[test]
    fn names_every_value_after_joining_what_cannot_be() {
        let (mut orders, mut never) = (settled(), settled());
        assert!(!never.narrow(
            0,
            Bounds {
                low: 10,
                high: None
            }
        ));
        orders.join(&never);
        assert_eq!(orders.moved().take(3).collect::<Vec<_>>(), [0, 1, 2]);
        assert_eq!(orders, settled());
    }
}
