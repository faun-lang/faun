//! Track numeric relations of the form `±x ±y <= c` (Miné, 2006).
//!
//! A closed octagon returns bounds with one matrix lookup. Integer closure
//! follows Bagnara, Hill and Zaffanella (2008).

mod differences;

use crate::Bounds;
pub(super) use differences::Differences;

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

const fn bar(node: usize) -> usize {
    node ^ 1
}

const fn plus(a: Bound, b: Bound) -> Bound {
    if a >= INFINITE || b >= INFINITE {
        INFINITE
    } else {
        a + b
    }
}

const fn even(bound: Bound) -> Bound {
    if bound >= INFINITE {
        bound
    } else {
        bound - bound.rem_euclid(2)
    }
}

/// Widen to the next machine width so a small increase need not immediately
/// lose the bound.
#[cfg(test)]
fn threshold(bound: Bound, scale: Bound) -> Bound {
    [
        0,
        Bound::from(u8::MAX),
        Bound::from(u16::MAX),
        Bound::from(u32::MAX),
        Bound::from(u64::MAX),
    ]
    .into_iter()
    .map(|width| width * scale)
    .find(|&width| width >= bound)
    .unwrap_or(INFINITE)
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

    /// Encode `x + y <= bound`.
    #[cfg(test)]
    const fn sum(x: usize, y: usize, bound: Bound) -> Self {
        Self {
            from: node(x, Sign::Positive),
            to: node(y, Sign::Negative),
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

    /// The reflected constraint keeps the matrix coherent.
    const fn turned(self) -> Self {
        Self {
            from: bar(self.to),
            to: bar(self.from),
            bound: self.bound,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Octagon {
    side: usize,
    entries: Vec<Bound>,
}

impl Octagon {
    pub(super) fn top(variables: usize) -> Self {
        let side = 2 * variables;
        let mut entries = vec![INFINITE; side * side];
        for at in 0..side {
            entries[at * side + at] = 0;
        }
        Self { side, entries }
    }

    #[cfg(test)]
    pub(super) const fn variables(&self) -> usize {
        self.side / 2
    }

    pub(super) fn get(&self, from: usize, to: usize) -> Bound {
        self.entries[from * self.side + to]
    }

    fn put(&mut self, from: usize, to: usize, bound: Bound) {
        self.entries[from * self.side + to] = bound;
    }

    /// The matrix must be closed after adding these constraints.
    pub(super) fn assume(&mut self, constraint: Constraint) {
        for Constraint { from, to, bound } in [constraint, constraint.turned()] {
            if bound < self.get(from, to) {
                self.put(from, to, bound);
            }
        }
    }

    pub(super) fn bounds(&self, variable: usize) -> Bounds {
        let (plus, minus) = (
            node(variable, Sign::Positive),
            node(variable, Sign::Negative),
        );
        let (high, low) = (self.get(plus, minus), self.get(minus, plus));
        let least = if low >= INFINITE {
            0
        } else {
            let least = (-low).div_euclid(2) + Bound::from((-low).rem_euclid(2) != 0);
            u64::try_from(least.max(0)).unwrap_or(u64::MAX)
        };
        let greatest = if high >= INFINITE {
            None
        } else if high < 0 {
            return Bounds::NOTHING;
        } else {
            u64::try_from(high.div_euclid(2)).ok()
        };
        let bounds = Bounds {
            low: least,
            high: greatest,
        };
        if bounds.is_nothing() {
            Bounds::NOTHING
        } else {
            bounds
        }
    }

    #[cfg(test)]
    fn bound(&mut self, variable: usize, bounds: Bounds) {
        self.assume(Constraint::least(variable, Bound::from(bounds.low)));
        if let Some(high) = bounds.high {
            self.assume(Constraint::most(variable, Bound::from(high)));
        }
    }

    /// The remaining variables retain their existing constraints and closure.
    pub(super) fn forget(&mut self, variable: usize) {
        for own in [
            node(variable, Sign::Positive),
            node(variable, Sign::Negative),
        ] {
            for other in 0..self.side {
                if other != own {
                    self.put(own, other, INFINITE);
                    self.put(other, own, INFINITE);
                }
            }
        }
        self.put(
            node(variable, Sign::Positive),
            node(variable, Sign::Negative),
            INFINITE,
        );
        self.put(
            node(variable, Sign::Negative),
            node(variable, Sign::Positive),
            INFINITE,
        );
    }

    /// The variable must be unrelated to all other variables.
    pub(super) fn introduce(&mut self, variable: usize, bounds: Bounds) {
        let (plus, minus) = (
            node(variable, Sign::Positive),
            node(variable, Sign::Negative),
        );
        self.put(minus, plus, -2 * Bound::from(bounds.low));
        if let Some(high) = bounds.high {
            self.put(plus, minus, 2 * Bound::from(high));
        }
        for own in [plus, minus] {
            let mine = self.get(own, bar(own));
            for other in 0..self.side {
                if other / 2 == variable {
                    continue;
                }
                let theirs = self.get(bar(other), other);
                if mine < INFINITE && theirs < INFINITE {
                    let halves = mine.midpoint(theirs);
                    if halves < self.get(own, other) {
                        self.put(own, other, halves);
                        self.put(bar(other), bar(own), halves);
                    }
                }
            }
        }
    }

    /// The fresh variable must be unrelated to all others. Assignment is linear
    /// if its own bounds do not tighten any existing constraint.
    #[expect(
        clippy::too_many_lines,
        reason = "the row moved, the bounds moved, the row tightened, then the bounds of its own"
    )]
    pub(super) fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool {
        let (up, down) = (node(fresh, Sign::Positive), node(fresh, Sign::Negative));
        let (above, below) = (node(from, Sign::Positive), node(from, Sign::Negative));
        let own = (self.get(up, down), self.get(down, up));
        self.forget(fresh);
        for other in 0..self.side {
            if other / 2 == fresh {
                continue;
            }
            if let Some(most) = most {
                let through = plus(most, self.get(above, other));
                self.put(up, other, through);
                self.put(bar(other), down, through);
            }
            if let Some(least) = least {
                let through = plus(-least, self.get(below, other));
                self.put(down, other, through);
                self.put(bar(other), up, through);
            }
        }
        if let Some(most) = most {
            self.put(up, down, even(plus(2 * most, self.get(above, below))));
        }
        if let Some(least) = least {
            self.put(down, up, even(plus(-2 * least, self.get(below, above))));
        }
        for mine in [up, down] {
            let own = self.get(mine, bar(mine));
            if own >= INFINITE {
                continue;
            }
            for other in 0..self.side {
                if other / 2 == fresh {
                    continue;
                }
                let theirs = self.get(bar(other), other);
                if theirs < INFINITE {
                    let halves = own.midpoint(theirs);
                    if halves < self.get(mine, other) {
                        self.put(mine, other, halves);
                        self.put(bar(other), bar(mine), halves);
                    }
                }
            }
        }
        self.add(Constraint {
            from: up,
            to: down,
            bound: own.0,
        }) && self.add(Constraint {
            from: down,
            to: up,
            bound: own.1,
        })
    }

    pub(super) fn is_empty(&self) -> bool {
        (0..self.side).any(|at| self.get(at, at) < 0)
    }

    pub(super) fn close(&mut self) -> bool {
        let mut reach = Vec::with_capacity(self.side);
        for via in 0..self.side {
            self.shorten_through(via, &mut reach);
        }
        self.tighten()
    }

    /// Only paths whose two endpoints reach and are reached by `via` can
    /// shorten. Passing through `via` cannot change which nodes it reaches,
    /// so `reach` keeps each with its bound, read once.
    fn shorten_through(&mut self, via: usize, reach: &mut Vec<(usize, Bound)>) {
        let side = self.side;
        reach.clear();
        let along = &self.entries[via * side..][..side];
        reach.extend(
            along
                .iter()
                .copied()
                .enumerate()
                .filter(|&(_, bound)| bound < INFINITE),
        );
        if reach.is_empty() {
            return;
        }
        for from in 0..side {
            let first = self.get(from, via);
            if first >= INFINITE {
                continue;
            }
            let row = &mut self.entries[from * side..][..side];
            for &(to, along) in reach.iter() {
                let through = first + along;
                if through < row[to] {
                    row[to] = through;
                }
            }
            // Only an infeasible system shortens the row the rest read.
            if from == via && first < 0 {
                for (to, along) in reach.iter_mut() {
                    *along = row[*to];
                }
            }
        }
    }

    /// Only paths through the new constraint's endpoints can shorten, so
    /// incremental closure takes quadratic time.
    pub(super) fn add(&mut self, constraint: Constraint) -> bool {
        self.add_all(&[constraint])
    }

    /// Only paths through new constraint endpoints can shorten.
    pub(super) fn add_all(&mut self, constraints: &[Constraint]) -> bool {
        let mut through: Vec<usize> = Vec::with_capacity(4 * constraints.len());
        let own: Vec<Bound> = (0..self.side).map(|at| self.get(at, bar(at))).collect();
        for &constraint in constraints {
            if constraint.bound < self.get(constraint.from, constraint.to) {
                self.assume(constraint);
                through.extend([
                    constraint.from,
                    constraint.to,
                    bar(constraint.from),
                    bar(constraint.to),
                ]);
            }
        }
        if through.is_empty() {
            return !self.is_empty();
        }
        through.sort_unstable();
        through.dedup();
        if through.len() >= self.side {
            return self.close();
        }
        let mut reach = Vec::with_capacity(self.side);
        for &via in &through {
            self.shorten_through(via, &mut reach);
        }
        self.tighten_since(Some(&own))
    }

    pub(super) fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool {
        let mut said = vec![Constraint::least(variable, Bound::from(bounds.low))];
        if let Some(high) = bounds.high {
            said.push(Constraint::most(variable, Bound::from(high)));
        }
        self.add_all(&said)
    }

    /// Integer closure requires even unary bounds after shortest-path closure.
    fn tighten(&mut self) -> bool {
        self.tighten_since(None)
    }

    /// A bound can tighten from changed unary bounds only in their rows and
    /// columns.
    #[expect(
        clippy::too_many_lines,
        reason = "the integer steps of closing, then strengthening what moved"
    )]
    fn tighten_since(&mut self, own: Option<&[Bound]>) -> bool {
        let side = self.side;
        if self.is_empty() {
            return false;
        }
        for at in 0..side {
            let own = even(self.get(at, bar(at)));
            self.put(at, bar(at), own);
        }
        for at in (0..side).step_by(2) {
            if plus(self.get(at, bar(at)), self.get(bar(at), at)) < 0 {
                self.put(at, at, -1);
                return false;
            }
        }
        let moved: Vec<usize> = (0..side)
            .filter(|&at| own.is_none_or(|own| own[at] != self.get(at, bar(at))))
            .collect();
        let strengthen = |matrix: &mut Self, from: usize, to: usize| {
            let (mine, theirs) = (matrix.get(from, bar(from)), matrix.get(bar(to), to));
            if mine < INFINITE && theirs < INFINITE {
                let halves = mine.midpoint(theirs);
                if halves < matrix.get(from, to) {
                    matrix.put(from, to, halves);
                }
            }
        };
        if own.is_none() || moved.len() * 2 >= side {
            for from in 0..side {
                for to in 0..side {
                    strengthen(self, from, to);
                }
            }
        } else {
            for &at in &moved {
                for other in 0..side {
                    strengthen(self, at, other);
                    strengthen(self, other, bar(at));
                }
            }
        }
        for at in 0..side {
            self.put(at, at, 0);
        }
        true
    }

    pub(super) fn join(&mut self, other: &Self) {
        // Most rows remain unchanged across match arms, so equality avoids
        // visiting each entry of those rows.
        let side = self.side.max(1);
        for (stored, other) in self
            .entries
            .chunks_mut(side)
            .zip(other.entries.chunks(side))
        {
            if stored != other {
                for (stored, other) in stored.iter_mut().zip(other) {
                    *stored = (*stored).max(*other);
                }
            }
        }
    }

    /// Keep the widened result open before the next widening, or closure may
    /// restore a dropped constraint and prevent convergence.
    #[cfg(test)]
    fn widen(&mut self, newer: &Self) {
        let side = self.side;
        for from in 0..side {
            for to in 0..side {
                let found = newer.get(from, to);
                if found > self.get(from, to) {
                    self.put(
                        from,
                        to,
                        threshold(found, if to == bar(from) { 2 } else { 1 }),
                    );
                }
            }
        }
    }
}

pub(super) trait Domain: Clone + std::fmt::Debug + PartialEq {
    /// The solver skips building a domain when it tracks intervals alone.
    const RELATES: bool = true;
    /// Which relations to carry between distinct parameters, visiting
    /// both orders of each pair.
    const PARAMETER_SIGNS: &'static [(Sign, Sign)] = &SIGNS;
    const DIRECT_FACTS: bool = false;
    const DIRECT_QUEUE: bool = false;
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

impl Domain for Octagon {
    fn top(variables: usize) -> Self {
        Self::top(variables)
    }
    fn get(&self, from: usize, to: usize) -> Bound {
        Self::get(self, from, to)
    }
    fn bounds(&self, variable: usize) -> Bounds {
        Self::bounds(self, variable)
    }
    fn forget(&mut self, variable: usize) {
        Self::forget(self, variable);
    }
    fn introduce(&mut self, variable: usize, bounds: Bounds) {
        Self::introduce(self, variable, bounds);
    }
    fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool {
        Self::assign(self, fresh, from, least, most)
    }
    fn add(&mut self, constraint: Constraint) -> bool {
        Self::add(self, constraint)
    }
    fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool {
        Self::narrow(self, variable, bounds)
    }
    fn add_all(&mut self, constraints: &[Constraint]) -> bool {
        Self::add_all(self, constraints)
    }
    fn assume(&mut self, constraint: Constraint) {
        Self::assume(self, constraint);
    }
    fn close(&mut self) -> bool {
        Self::close(self)
    }
    fn join(&mut self, other: &Self) {
        Self::join(self, other);
    }
}

#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Zone(Octagon);

#[cfg(test)]
impl Zone {
    fn differences(&mut self) {
        let side = 2 * self.0.variables();
        for from in 0..side {
            for to in 0..side {
                if from / 2 != to / 2 && from % 2 != to % 2 {
                    self.0.put(from, to, INFINITE);
                }
            }
        }
    }
}

#[cfg(test)]
impl Domain for Zone {
    fn top(variables: usize) -> Self {
        Self(Octagon::top(variables))
    }
    fn get(&self, from: usize, to: usize) -> Bound {
        self.0.get(from, to)
    }
    fn bounds(&self, variable: usize) -> Bounds {
        self.0.bounds(variable)
    }
    fn forget(&mut self, variable: usize) {
        self.0.forget(variable);
    }
    fn introduce(&mut self, variable: usize, bounds: Bounds) {
        self.0.introduce(variable, bounds);
        self.differences();
    }
    fn assign(
        &mut self,
        fresh: usize,
        from: usize,
        least: Option<Bound>,
        most: Option<Bound>,
    ) -> bool {
        let holds = self.0.assign(fresh, from, least, most);
        self.differences();
        holds
    }
    fn add(&mut self, constraint: Constraint) -> bool {
        let holds = self.0.add(constraint);
        self.differences();
        holds
    }
    fn narrow(&mut self, variable: usize, bounds: Bounds) -> bool {
        let holds = self.0.narrow(variable, bounds);
        self.differences();
        holds
    }
    fn assume(&mut self, constraint: Constraint) {
        self.0.assume(constraint);
    }
    fn close(&mut self) -> bool {
        let holds = self.0.close();
        self.differences();
        holds
    }
    fn join(&mut self, other: &Self) {
        self.0.join(&other.0);
    }
}

/// Use intervals as a baseline when testing whether relations improve bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Intervals<const DIRECT: bool = false, const QUEUE: bool = false>;

impl<const DIRECT: bool, const QUEUE: bool> Domain for Intervals<DIRECT, QUEUE> {
    const DIRECT_FACTS: bool = DIRECT;
    const DIRECT_QUEUE: bool = QUEUE;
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

#[cfg(test)]
mod tests {
    use super::*;

    fn points(variables: usize, limit: i128) -> Vec<Vec<i128>> {
        let mut all = vec![Vec::new()];
        for _ in 0..variables {
            all = all
                .into_iter()
                .flat_map(|point| {
                    (0..=limit).map(move |value| {
                        let mut point = point.clone();
                        point.push(value);
                        point
                    })
                })
                .collect();
        }
        all
    }

    fn value(point: &[i128], node: usize) -> i128 {
        if node.is_multiple_of(2) {
            point[node / 2]
        } else {
            -point[node / 2]
        }
    }

    fn meets(point: &[i128], constraints: &[Constraint]) -> bool {
        constraints.iter().all(|constraint| {
            value(point, constraint.from) - value(point, constraint.to) <= constraint.bound
        })
    }

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self, below: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) % below
        }
    }

    fn random_constraints(random: &mut Lcg, variables: usize, count: usize) -> Vec<Constraint> {
        (0..count)
            .map(|_| {
                let from =
                    usize::try_from(random.next(2 * u64::try_from(variables).unwrap())).unwrap();
                let to =
                    usize::try_from(random.next(2 * u64::try_from(variables).unwrap())).unwrap();
                let bound = i128::from(random.next(13)) - 6;
                Constraint { from, to, bound }
            })
            .filter(|constraint| constraint.from != constraint.to)
            .collect()
    }

    #[test]
    fn closure_is_exact_for_small_integers() {
        let mut random = Lcg(7);
        let (variables, limit) = (3, 5);
        let space = points(variables, limit);
        for _ in 0..400 {
            let constraints = random_constraints(&mut random, variables, 4);
            let mut octagon = Octagon::top(variables);
            for variable in 0..variables {
                octagon.bound(
                    variable,
                    Bounds {
                        low: 0,
                        high: Some(u64::try_from(limit).unwrap()),
                    },
                );
            }
            for &c in &constraints {
                octagon.assume(c);
            }
            let inside: Vec<_> = space
                .iter()
                .filter(|point| meets(point, &constraints))
                .collect();
            let feasible = octagon.close();
            assert_eq!(feasible, !inside.is_empty(), "{constraints:?}");
            if !feasible {
                continue;
            }
            for from in 0..2 * variables {
                for to in 0..2 * variables {
                    let most = inside
                        .iter()
                        .map(|point| value(point, from) - value(point, to))
                        .max()
                        .unwrap();
                    assert_eq!(octagon.get(from, to), most, "{constraints:?} {from} {to}");
                }
            }
        }
    }

    #[test]
    fn incremental_constraint_matches_full_closure() {
        let mut random = Lcg(11);
        let variables = 4;
        for _ in 0..400 {
            let constraints = random_constraints(&mut random, variables, 6);
            let mut stepped = Octagon::top(variables);
            let mut afresh = Octagon::top(variables);
            for variable in 0..variables {
                let bounds = Bounds {
                    low: 0,
                    high: Some(9),
                };
                stepped.bound(variable, bounds);
                afresh.bound(variable, bounds);
            }
            let mut feasible = stepped.close();
            for &constraint in &constraints {
                feasible = feasible && stepped.add(constraint);
                afresh.assume(constraint);
            }
            assert_eq!(feasible, afresh.close(), "{constraints:?}");
            if feasible {
                assert_eq!(stepped, afresh, "{constraints:?}");
            }
        }
    }

    #[test]
    fn propagates_later_bounds_through_guards() {
        let (i, len) = (0, 1);
        let mut octagon = Octagon::top(2);
        octagon.bound(i, Bounds::ANY);
        octagon.bound(len, Bounds::ANY);
        assert!(octagon.close());
        assert!(octagon.add(Constraint::difference(i, len, -1)));
        assert_eq!(octagon.bounds(i), Bounds::ANY);
        assert!(octagon.add(Constraint::most(len, 10)));
        assert_eq!(
            octagon.bounds(i),
            Bounds {
                low: 0,
                high: Some(9)
            }
        );
        assert_eq!(
            octagon.bounds(len),
            Bounds {
                low: 1,
                high: Some(10)
            }
        );
    }

    #[test]
    fn bounds_operands_from_sum_guards() {
        let (bit, sum, total) = (0, 1, 2);
        let mut octagon = Octagon::top(3);
        for variable in 0..3 {
            octagon.bound(variable, Bounds::ANY);
        }
        octagon.bound(total, Bounds::at(100).or(Bounds::at(0)));
        assert!(octagon.close());
        assert!(octagon.add(Constraint::difference(sum, bit, 9)));
        assert!(octagon.add(Constraint::difference(bit, sum, -9)));
        assert!(octagon.add(Constraint::difference(sum, total, 0)));
        assert_eq!(
            octagon.bounds(bit),
            Bounds {
                low: 0,
                high: Some(91)
            }
        );
        assert!(!octagon.add(Constraint::least(bit, 92)));
        assert_eq!(octagon.bounds(bit), Bounds::NOTHING);
    }

    #[test]
    fn join_preserves_shared_sum() {
        let mut first = Octagon::top(2);
        first.bound(0, Bounds::at(0));
        first.bound(1, Bounds::at(5));
        assert!(first.close());
        let mut second = Octagon::top(2);
        second.bound(0, Bounds::at(1));
        second.bound(1, Bounds::at(4));
        assert!(second.close());
        first.join(&second);
        assert_eq!(
            first.bounds(0),
            Bounds {
                low: 0,
                high: Some(1)
            }
        );
        assert_eq!(
            first.get(node(0, Sign::Positive), node(1, Sign::Negative)),
            5
        );
        assert_eq!(
            first.get(node(0, Sign::Negative), node(1, Sign::Positive)),
            -5
        );
        let mut closed = first.clone();
        assert!(closed.close());
        assert_eq!(closed, first);
    }

    /// The fixed sum of count and rest survives every iteration, although each
    /// individual bound changes.
    #[test]
    fn widening_preserves_count_relation() {
        let (count, rest) = (0, 1);
        let mut entry = Octagon::top(2);
        entry.bound(count, Bounds::at(0));
        entry.bound(
            rest,
            Bounds {
                low: 0,
                high: Some(5),
            },
        );
        assert!(entry.close());
        let mut stored = entry.clone();
        for _ in 0..8 {
            let mut walked = stored.clone();
            assert!(walked.close());
            assert!(walked.add(Constraint::least(rest, 1)));
            let mut stepped = Octagon::top(2);
            let (low, high) = (walked.bounds(count), walked.bounds(rest));
            stepped.bound(count, low.up());
            stepped.bound(rest, high.down());
            let sum = walked.get(node(count, Sign::Positive), node(rest, Sign::Negative));
            stepped.assume(Constraint::sum(count, rest, sum));
            assert!(stepped.close());
            let mut next = entry.clone();
            next.join(&stepped);
            let previous = stored.clone();
            stored.widen(&next);
            if stored == previous {
                break;
            }
        }
        let mut closed = stored.clone();
        assert!(closed.close());
        assert_eq!(
            closed.bounds(count),
            Bounds {
                low: 0,
                high: Some(5)
            }
        );
    }

    #[test]
    fn widens_to_machine_widths() {
        let mut stored = Octagon::top(1);
        stored.bound(0, Bounds::at(300));
        let mut found = Octagon::top(1);
        found.bound(
            0,
            Bounds {
                low: 299,
                high: Some(301),
            },
        );
        stored.widen(&found);
        assert_eq!(
            stored.bounds(0),
            Bounds {
                low: 0,
                high: Some(u64::from(u16::MAX))
            }
        );
        let mut beyond = Octagon::top(1);
        beyond.bound(0, Bounds::at(u64::MAX));
        stored.widen(&beyond);
        assert_eq!(stored.bounds(0).high, Some(u64::MAX));
        let mut endless = Octagon::top(1);
        endless.bound(0, Bounds::ANY);
        stored.widen(&endless);
        assert_eq!(stored.bounds(0), Bounds::ANY);
    }

    #[test]
    fn introducing_variable_matches_full_closure() {
        let mut random = Lcg(5);
        for _ in 0..200 {
            let constraints = random_constraints(&mut random, 3, 4);
            let mut octagon = Octagon::top(3);
            for variable in 0..3 {
                octagon.bound(
                    variable,
                    Bounds {
                        low: 0,
                        high: Some(9),
                    },
                );
            }
            for &c in &constraints {
                octagon.assume(c);
            }
            if !octagon.close() {
                continue;
            }
            octagon.forget(1);
            let bounds = Bounds {
                low: random.next(4),
                high: Some(4 + random.next(4)),
            };
            let mut added = octagon.clone();
            assert!(added.add(Constraint::least(1, Bound::from(bounds.low))));
            assert!(added.add(Constraint::most(1, Bound::from(bounds.high.unwrap()))));
            octagon.introduce(1, bounds);
            assert_eq!(octagon, added, "{constraints:?}");
        }
    }

    #[test]
    fn assignment_matches_full_closure() {
        let mut random = Lcg(17);
        for _ in 0..400 {
            let constraints = random_constraints(&mut random, 3, 4);
            let mut octagon = Octagon::top(3);
            for variable in 0..3 {
                octagon.bound(
                    variable,
                    Bounds {
                        low: 0,
                        high: Some(9),
                    },
                );
            }
            for &c in &constraints {
                octagon.assume(c);
            }
            if !octagon.close() {
                continue;
            }
            octagon.forget(2);
            let own = Bounds {
                low: random.next(5),
                high: Some(5 + random.next(10)),
            };
            octagon.introduce(2, own);
            let least = Bound::from(random.next(5)) - 2;
            let most = least + Bound::from(random.next(4));
            let mut added = octagon.clone();
            let feasible = added.add(Constraint::difference(2, 0, most))
                && added.add(Constraint::difference(0, 2, -least));
            assert_eq!(octagon.assign(2, 0, Some(least), Some(most)), feasible);
            if feasible {
                assert_eq!(octagon, added, "{constraints:?} {own:?} {least} {most}");
            }
        }
    }

    #[test]
    fn narrowing_matches_full_closure() {
        let mut random = Lcg(23);
        for _ in 0..300 {
            let constraints = random_constraints(&mut random, 3, 4);
            let mut octagon = Octagon::top(3);
            for variable in 0..3 {
                octagon.bound(
                    variable,
                    Bounds {
                        low: 0,
                        high: Some(9),
                    },
                );
            }
            for &constraint in &constraints {
                octagon.assume(constraint);
            }
            if !octagon.close() {
                continue;
            }
            let bounds = Bounds {
                low: random.next(5),
                high: Some(3 + random.next(7)),
            };
            let mut added = octagon.clone();
            let feasible = added.add(Constraint::least(1, Bound::from(bounds.low)))
                && added.add(Constraint::most(1, Bound::from(bounds.high.unwrap())));
            assert_eq!(octagon.narrow(1, bounds), feasible);
            if feasible {
                assert_eq!(octagon, added, "{constraints:?} {bounds:?}");
            }
        }
    }

    #[test]
    fn forgetting_preserves_other_bounds() {
        let mut octagon = Octagon::top(3);
        octagon.bound(0, Bounds::at(2));
        octagon.assume(Constraint::difference(1, 0, 3));
        octagon.assume(Constraint::difference(2, 1, 0));
        assert!(octagon.close());
        assert_eq!(octagon.bounds(2).high, Some(5));
        octagon.forget(1);
        assert_eq!(octagon.bounds(2).high, Some(5));
        assert_eq!(octagon.bounds(1), Bounds::ANY);
        let mut closed = octagon.clone();
        assert!(closed.close());
        assert_eq!(closed, octagon);
    }
}
