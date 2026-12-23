//! The domain the range solver relates values in: an interval for each and
//! which of two is the smaller, the pentagons of Logozzo and Fähndrich
//! (2010). See docs/ranges.md.

use crate::Bounds;

/// Use a signed type wide enough for differences of naturals below `2^64`.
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

/// An interval for each value, and for each two which is the smaller,
/// held as differences with a variable that is always zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Orders {
    side: usize,
    entries: Vec<Bound>,
    empty: bool,
}

impl Orders {
    fn between(&self, from: usize, to: usize) -> Bound {
        self.entries[from * self.side + to]
    }

    fn put(&mut self, from: usize, to: usize, bound: Bound) {
        self.entries[from * self.side + to] = bound;
    }

    const fn order(bound: Bound) -> Bound {
        match bound.signum() {
            -1 => -1,
            0 => 0,
            _ => INFINITE,
        }
    }

    const fn accepted(from: usize, to: usize, bound: Bound) -> Bound {
        if from != 0 && to != 0 && from != to {
            Self::order(bound)
        } else {
            bound
        }
    }

    fn project(&mut self) {
        for from in 1..self.side {
            for to in 1..self.side {
                if from != to {
                    self.put(from, to, Self::order(self.between(from, to)));
                }
            }
        }
    }

    fn feasible(&self) -> bool {
        (0..self.side).all(|at| self.between(at, at) >= 0)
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
        // No path from `to` back to itself is shorter than none, so its own
        // row stays as it is read here.
        let mut reach = Vec::with_capacity(self.side);
        self.reach(to, &mut reach);
        for (source, row) in self.entries.chunks_exact_mut(self.side).enumerate() {
            if row[from] >= INFINITE {
                continue;
            }
            let first = row[from] + bound;
            for &(destination, last) in &reach {
                let found = Self::accepted(source, destination, first + last);
                row[destination] = row[destination].min(found);
            }
        }
        true
    }

    /// Replace `reach` with each value a bound relates `from` to, and it.
    fn reach(&self, from: usize, reach: &mut Vec<(usize, Bound)>) {
        let row = &self.entries[from * self.side..][..self.side];
        reach.clear();
        reach.extend(
            row.iter()
                .copied()
                .enumerate()
                .filter(|&(_, last)| last < INFINITE),
        );
    }

    /// Hold a value related to nothing yet, and what its bounds say of the
    /// others.
    pub(super) fn introduce(&mut self, variable: usize, bounds: Bounds) {
        let at = variable + 1;
        self.put(0, at, -Bound::from(bounds.low));
        if let Some(high) = bounds.high {
            self.put(at, 0, Bound::from(high));
        }
        for other in 1..self.side {
            if other == at {
                continue;
            }
            let lower = self.between(0, other);
            if lower < INFINITE
                && let Some(high) = bounds.high
            {
                self.put(
                    at,
                    other,
                    Self::accepted(at, other, lower + Bound::from(high)),
                );
            }
            let upper = self.between(other, 0);
            if upper < INFINITE {
                self.put(
                    other,
                    at,
                    Self::accepted(other, at, upper - Bound::from(bounds.low)),
                );
            }
        }
    }

    pub(super) fn top(variables: usize) -> Self {
        let side = variables + 1;
        let mut entries = vec![INFINITE; side * side];
        for at in 0..side {
            entries[at * side + at] = 0;
        }
        Self {
            side,
            entries,
            empty: false,
        }
    }

    /// The most `x - y` can be.
    pub(super) fn get(&self, x: usize, y: usize) -> Bound {
        self.between(x + 1, y + 1)
    }

    pub(super) fn bounds(&self, variable: usize) -> Bounds {
        let at = variable + 1;
        let lo = self.between(0, at);
        let hi = self.between(at, 0);
        let low = u64::try_from((-lo).max(0)).unwrap_or(u64::MAX);
        if hi < 0 || hi < Bound::from(low) {
            return Bounds::NOTHING;
        }
        Bounds {
            low,
            high: u64::try_from(hi).ok(),
        }
    }

    pub(super) fn forget(&mut self, variable: usize) {
        let at = variable + 1;
        for other in 0..self.side {
            if at != other {
                self.put(other, at, INFINITE);
                self.put(at, other, INFINITE);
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
            // Use the shift once to transfer order (x < y gives x + 1 <= y).
            // Only the projected facts are retained in the matrix.
            return self.sharpen(fresh + 1, from + 1, most)
                && self.sharpen(from + 1, fresh + 1, -least);
        }
        most.is_none_or(|most| self.add(Constraint::difference(fresh, from, most)))
            && least.is_none_or(|least| self.add(Constraint::difference(from, fresh, -least)))
    }

    pub(super) fn add(&mut self, Constraint { x, y, bound }: Constraint) -> bool {
        self.sharpen(x + 1, y + 1, Self::order(bound))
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

    pub(super) fn assume(&mut self, Constraint { x, y, bound }: Constraint) {
        let bound = Self::order(bound);
        if bound < self.get(x, y) {
            self.put(x + 1, y + 1, bound);
        }
    }

    pub(super) fn close(&mut self) -> bool {
        let mut reach = Vec::with_capacity(self.side);
        for via in 0..self.side {
            self.reach(via, &mut reach);
            for row in self.entries.chunks_exact_mut(self.side) {
                let first = row[via];
                if first < INFINITE {
                    for &(to, last) in &reach {
                        row[to] = row[to].min(first + last);
                    }
                }
            }
            if !self.feasible() {
                self.empty = true;
                return false;
            }
        }
        self.project();
        true
    }

    pub(super) fn join(&mut self, other: &Self) {
        if self.empty {
            self.clone_from(other);
            return;
        }
        if other.empty {
            return;
        }
        for (stored, other) in self.entries.iter_mut().zip(&other.entries) {
            *stored = (*stored).max(*other);
        }
    }
}
