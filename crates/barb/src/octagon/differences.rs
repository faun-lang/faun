//! Difference bounds with a distinguished zero variable for scalar ranges.

use super::{Bound, Constraint, Domain, INFINITE, Sign};
use crate::Bounds;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Differences<const ORDER_ONLY: bool, const QUEUE: bool = false> {
    side: usize,
    entries: Vec<Bound>,
    empty: bool,
}

impl<const ORDER_ONLY: bool, const QUEUE: bool> Differences<ORDER_ONLY, QUEUE> {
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

    const fn edge(constraint: Constraint) -> Option<(usize, usize, Bound)> {
        let x = constraint.from / 2 + 1;
        let y = constraint.to / 2 + 1;
        let bound = constraint.bound;
        match (Sign::of_node(constraint.from), Sign::of_node(constraint.to)) {
            (Sign::Positive, Sign::Positive) => Some((x, y, bound)),
            (Sign::Negative, Sign::Negative) => Some((y, x, bound)),
            (Sign::Positive, Sign::Negative) if x == y => Some((x, 0, bound.div_euclid(2))),
            (Sign::Negative, Sign::Positive) if x == y => Some((0, x, bound.div_euclid(2))),
            _ => None,
        }
    }

    const fn accepted(from: usize, to: usize, bound: Bound) -> Bound {
        if ORDER_ONLY && from != 0 && to != 0 && from != to {
            Self::order(bound)
        } else {
            bound
        }
    }

    fn project(&mut self) {
        if ORDER_ONLY {
            for from in 1..self.side {
                for to in 1..self.side {
                    if from != to {
                        self.put(from, to, Self::order(self.between(from, to)));
                    }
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
        let side = self.side;
        for source in 0..side {
            let first = self.between(source, from);
            if first >= INFINITE {
                continue;
            }
            for destination in 0..side {
                let last = self.between(to, destination);
                if last < INFINITE {
                    let at = source * side + destination;
                    self.entries[at] = self.entries[at].min(Self::accepted(
                        source,
                        destination,
                        first + bound + last,
                    ));
                }
            }
        }
        true
    }

    fn introduce_interval(&mut self, at: usize, bounds: Bounds) {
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
}

impl<const ORDER_ONLY: bool, const QUEUE: bool> Domain for Differences<ORDER_ONLY, QUEUE> {
    // The reverse pair already records -x + y. Sums are not represented.
    const PARAMETER_SIGNS: &'static [(Sign, Sign)] = &[(Sign::Positive, Sign::Positive)];
    const DIRECT_FACTS: bool = true;
    const DIRECT_QUEUE: bool = QUEUE;

    fn top(variables: usize) -> Self {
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

    fn get(&self, from: usize, to: usize) -> Bound {
        let constraint = Constraint { from, to, bound: 0 };
        if let Some((x, y, _)) = Self::edge(constraint) {
            let bound = self.between(x, y);
            if x == 0 || y == 0 {
                (2 * bound).min(INFINITE)
            } else {
                bound
            }
        } else {
            INFINITE
        }
    }

    fn bounds(&self, variable: usize) -> Bounds {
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

    fn forget(&mut self, variable: usize) {
        let at = variable + 1;
        for other in 0..self.side {
            if at != other {
                self.put(other, at, INFINITE);
                self.put(at, other, INFINITE);
            }
        }
    }

    fn introduce(&mut self, variable: usize, bounds: Bounds) {
        self.introduce_interval(variable + 1, bounds);
    }

    fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool {
        if ORDER_ONLY
            && let (Some(least), Some(most)) = (least, most)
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

    fn add(&mut self, constraint: Constraint) -> bool {
        let Some((from, to, bound)) = Self::edge(constraint) else {
            return true;
        };
        self.sharpen(from, to, Self::accepted(from, to, bound))
    }

    fn assume(&mut self, constraint: Constraint) {
        if let Some((from, to, bound)) = Self::edge(constraint) {
            let bound = Self::accepted(from, to, bound);
            if bound < self.between(from, to) {
                self.put(from, to, bound);
            }
        }
    }

    fn close(&mut self) -> bool {
        let mut reach = Vec::with_capacity(self.side);
        for via in 0..self.side {
            reach.clear();
            reach.extend((0..self.side).filter_map(|to| {
                let last = self.between(via, to);
                (last < INFINITE).then_some((to, last))
            }));
            for from in 0..self.side {
                let first = self.between(from, via);
                if first < INFINITE {
                    for &(to, last) in &reach {
                        let at = from * self.side + to;
                        self.entries[at] = self.entries[at].min(first + last);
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

    fn join(&mut self, other: &Self) {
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
