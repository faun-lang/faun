//! The domains the range solver relates values in: an interval for each,
//! or those and which of two is the smaller, the pentagons of Logozzo and
//! Fähndrich (2010). See docs/ranges.md.

mod orders;

use crate::Bounds;
pub(super) use orders::Orders;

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

pub(super) trait Domain: Clone + std::fmt::Debug + PartialEq {
    /// The solver skips building a domain when it tracks intervals alone.
    const RELATES: bool = true;
    fn top(variables: usize) -> Self;
    /// The most `x - y` can be.
    fn get(&self, x: usize, y: usize) -> Bound;
    fn bounds(&self, variable: usize) -> Bounds;
    fn forget(&mut self, variable: usize);
    fn introduce(&mut self, variable: usize, bounds: Bounds);
    fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool;
    fn add(&mut self, constraint: Constraint) -> bool;
    fn add_all(&mut self, constraints: &[Constraint]) -> bool {
        constraints.iter().all(|&constraint| self.add(constraint))
    }
    fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool;
    fn assume(&mut self, constraint: Constraint);
    fn close(&mut self) -> bool;
    fn join(&mut self, other: &Self);
}

/// Intervals alone, for a question that needs no relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Intervals;

impl Domain for Intervals {
    const RELATES: bool = false;
    fn top(_: usize) -> Self {
        Self
    }
    fn get(&self, _: usize, _: usize) -> Bound {
        INFINITE
    }
    fn bounds(&self, _: usize) -> Bounds {
        Bounds::ANY
    }
    fn forget(&mut self, _: usize) {}
    fn introduce(&mut self, _: usize, _: Bounds) {}
    fn assign(&mut self, _: usize, _: usize, _: Option<Bound>, _: Option<Bound>) -> bool {
        true
    }
    fn add(&mut self, _: Constraint) -> bool {
        true
    }
    fn narrow(&mut self, _: usize, _: Bounds) -> bool {
        true
    }
    fn assume(&mut self, _: Constraint) {}
    fn close(&mut self) -> bool {
        true
    }
    fn join(&mut self, _: &Self) {}
}
