//! The domains the range solver relates values in: an interval for each,
//! or those and which of two is the smaller, the pentagons of Logozzo and
//! Fähndrich (2010). See docs/ranges.md.

mod orders;

use crate::Bounds;
pub(super) use orders::Orders;

/// Use a signed type wide enough for differences of naturals below `2^64`.
pub(super) type Bound = i128;

pub(super) const INFINITE: Bound = i128::MAX / 8;

/// The four ways two values' nodes pair.
pub(super) const SIGNS: [(Sign, Sign); 4] = [
    (Sign::Positive, Sign::Positive),
    (Sign::Positive, Sign::Negative),
    (Sign::Negative, Sign::Positive),
    (Sign::Negative, Sign::Negative),
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sign {
    Positive,
    Negative,
}

impl Sign {
    pub(super) const fn of_node(node: usize) -> Self {
        if node % 2 == 1 {
            Self::Negative
        } else {
            Self::Positive
        }
    }

    pub(super) const fn opposite(self) -> Self {
        match self {
            Self::Positive => Self::Negative,
            Self::Negative => Self::Positive,
        }
    }
}

/// Each variable has distinct positive and negative nodes.
pub(super) const fn node(variable: usize, sign: Sign) -> usize {
    2 * variable
        + match sign {
            Sign::Positive => 0,
            Sign::Negative => 1,
        }
}

/// Each constraint represents `u - v <= bound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Constraint {
    pub from: usize,
    pub to: usize,
    pub bound: Bound,
}

impl Constraint {
    /// Encode `x - y <= bound`.
    pub(super) const fn difference(x: usize, y: usize, bound: Bound) -> Self {
        Self {
            from: node(x, Sign::Positive),
            to: node(y, Sign::Positive),
            bound,
        }
    }

    pub(super) const fn most(x: usize, bound: Bound) -> Self {
        Self {
            from: node(x, Sign::Positive),
            to: node(x, Sign::Negative),
            bound: 2 * bound,
        }
    }

    pub(super) const fn least(x: usize, bound: Bound) -> Self {
        Self {
            from: node(x, Sign::Negative),
            to: node(x, Sign::Positive),
            bound: -2 * bound,
        }
    }

    pub(super) const fn variables(self) -> (usize, usize) {
        (self.from / 2, self.to / 2)
    }

    pub(super) const fn renamed(self, x: usize, y: usize) -> Self {
        Self {
            from: node(x, Sign::of_node(self.from)),
            to: node(y, Sign::of_node(self.to)),
            bound: self.bound,
        }
    }

    pub(super) const fn own(self) -> bool {
        self.from / 2 == self.to / 2
    }
}

pub(super) trait Domain: Clone + std::fmt::Debug + PartialEq {
    /// The solver skips building a domain when it tracks intervals alone.
    const RELATES: bool = true;
    /// Which relations to carry between distinct parameters, visiting
    /// both orders of each pair.
    const PARAMETER_SIGNS: &'static [(Sign, Sign)] = &SIGNS;
    fn top(variables: usize) -> Self;
    fn get(&self, from: usize, to: usize) -> Bound;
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
    fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool {
        self.add(Constraint::least(variable, Bound::from(bounds.low)))
            && bounds
                .high
                .is_none_or(|high| self.add(Constraint::most(variable, Bound::from(high))))
    }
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
    fn assume(&mut self, _: Constraint) {}
    fn close(&mut self) -> bool {
        true
    }
    fn join(&mut self, _: &Self) {}
}
