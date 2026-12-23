//! Linear equalities and upper bounds preserved on recursive edges.

use crate::Bounds;
use crate::domain::{Bound, INFINITE, Orders};

use super::{CONSTANT, Moved, OffsetLimit};
use crate::solve::{Divisor, ProductLimit, Thresholds};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pair {
    pub(crate) first: usize,
    pub(crate) second: usize,
    pub(super) limits: [Bounds; 2],
    left: Bound,
    right: Bound,
    upper_only: bool,
    resets: Vec<[Moved; 2]>,
    anchors: Vec<usize>,
}

/// One of a pair starts as an anchor less `less` times at most `factor`,
/// the other at most `offset`.
#[derive(Clone, Copy)]
struct Multiple {
    less: u64,
    factor: Bound,
    offset: Bound,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    low: Bound,
    high: Bound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PairBounds {
    span: Span,
    ceilings: Vec<Ceiling>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Ceiling {
    difference: Bound,
    /// What is taken off the anchor for the two bounds after this.
    less: u64,
    /// The most either of the pair can be divided by that.
    quotient: Bound,
    /// The most the pair's sum can be where that is zero.
    at_zero: Bound,
}

pub(super) fn find(calls: &[Vec<Option<Moved>>], params: usize) -> Vec<Pair> {
    if calls.is_empty() {
        return Vec::new();
    }
    let stable: Vec<_> = (0..params)
        .map(|param| {
            calls.iter().all(|call| {
                call[param]
                    .is_some_and(|moved| moved.param == param && moved.by == 0 && moved.is_exact())
            })
        })
        .collect();
    let mut pairs = Vec::new();
    for first in 0..params {
        for second in first + 1..params {
            if let Some(pair) = Pair::of(calls, first, second, &stable)
                .or_else(|| Pair::potential(calls, first, second, &stable))
            {
                pairs.push(pair);
            }
        }
    }
    pairs
}

impl Pair {
    fn of(
        calls: &[Vec<Option<Moved>>],
        first: usize,
        second: usize,
        stable: &[bool],
    ) -> Option<Self> {
        let mut ratio = None;
        let mut resets = Vec::new();
        for call in calls {
            let [left, right] = [call[first]?, call[second]?];
            if !left.is_exact() || !right.is_exact() {
                return None;
            }
            if left.param != first || right.param != second {
                let from_entry = |moved: Moved| moved.param == CONSTANT || stable[moved.param];
                if !from_entry(left) || !from_entry(right) {
                    return None;
                }
                if !resets.contains(&[left, right]) {
                    resets.push([left, right]);
                }
                continue;
            }
            if left.by == 0 && right.by == 0 {
                continue;
            }
            let next = coefficients(left.by, right.by)?;
            if ratio.is_some_and(|ratio| ratio != next) {
                return None;
            }
            ratio = Some(next);
        }
        let (left, right) = ratio?;
        Some(Self {
            first,
            second,
            limits: [Bounds::ANY; 2],
            left: Bound::from(left),
            right: Bound::from(right),
            upper_only: false,
            resets,
            anchors: Self::anchors(left, right, stable),
        })
    }

    fn potential(
        calls: &[Vec<Option<Moved>>],
        first: usize,
        second: usize,
        stable: &[bool],
    ) -> Option<Self> {
        // An opposing translation supplies a candidate sum. A sequence that
        // grows by a bounded amount can also bound a position by order.
        let (left, right) = potential_ratios(calls, first, second).find(|&(a, b)| {
            calls.iter().all(|call| {
                change(call[first], first, a)
                    .zip(change(call[second], second, b))
                    .and_then(|(left, right)| left.checked_add(right))
                    .is_some_and(|by| by <= 0)
            })
        })?;
        Some(Self {
            first,
            second,
            limits: [Bounds::ANY; 2],
            left: Bound::from(left),
            right: Bound::from(right),
            upper_only: true,
            resets: Vec::new(),
            anchors: Self::anchors(left, right, stable),
        })
    }

    fn anchors(left: i64, right: i64, stable: &[bool]) -> Vec<usize> {
        if left != 1 || right != 1 {
            return Vec::new();
        }
        stable
            .iter()
            .enumerate()
            .filter_map(|(at, &stable)| stable.then_some(at))
            .collect()
    }

    pub(crate) fn entry(
        &self,
        values: &[Bounds],
        relations: Option<&Orders>,
        products: &[ProductLimit],
    ) -> Option<PairBounds> {
        let span = self.entry_span(values, relations)?;
        let ceilings = self
            .anchors
            .iter()
            .map(|&anchor| {
                let multiple = self.multiple(anchor, values, products);
                Ceiling {
                    difference: self.ceiling(anchor, values, relations),
                    less: multiple.map_or(0, |m| m.less),
                    quotient: multiple.map_or(INFINITE, |m| m.factor + m.offset),
                    at_zero: multiple.map_or(INFINITE, |m| m.offset),
                }
            })
            .collect();
        Some(PairBounds { span, ceilings })
    }

    fn entry_span(&self, values: &[Bounds], relations: Option<&Orders>) -> Option<Span> {
        // A list crossing the call has a target length limit, even if
        // the caller read it from a field with no known upper bound.
        let a = values[self.first].and(self.limits[0]);
        let b = values[self.second].and(self.limits[1]);
        if a.is_nothing() || b.is_nothing() {
            return None;
        }
        let a = Span::scaled(a, self.left);
        let b = Span::scaled(b, self.right);
        let mut span = a.plus(b);
        if self.upper_only {
            span.low = -INFINITE;
        }
        if let Some(relations) = relations
            && self.left == -self.right
            && self.left.abs() == 1
        {
            let (left, right) = if self.left > 0 {
                (self.first, self.second)
            } else {
                (self.second, self.first)
            };
            if !self.upper_only {
                span.low = span.low.max(-relations.get(right, left));
            }
            span.high = span.high.min(relations.get(left, right));
        }
        for &[a, b] in &self.resets {
            let reset =
                Span::of_move(a, self.left, values).plus(Span::of_move(b, self.right, values));
            span.low = span.low.min(reset.low);
            span.high = span.high.max(reset.high);
        }
        Some(span)
    }

    fn ceiling(&self, anchor: usize, values: &[Bounds], relations: Option<&Orders>) -> Bound {
        if values[anchor].is_nothing() {
            return INFINITE;
        }
        let largest = |param: usize| values[param].high.map_or(INFINITE, Bound::from);
        let difference = |param: usize| {
            let scalar = largest(param) - Bound::from(values[anchor].low);
            relations.map_or(scalar, |relations| scalar.min(relations.get(param, anchor)))
        };
        let add = |a: Bound, b: Bound| {
            if a >= INFINITE / 2 || b >= INFINITE / 2 {
                INFINITE
            } else {
                a + b
            }
        };
        let mut limit = add(largest(self.first), difference(self.second))
            .min(add(largest(self.second), difference(self.first)));
        for &[a, b] in &self.resets {
            let reset = if a.param == anchor {
                add(a.by, Span::of_move(b, 1, values).high)
            } else if b.param == anchor {
                add(b.by, Span::of_move(a, 1, values).high)
            } else {
                Span::of_move(a, 1, values)
                    .plus(Span::of_move(b, 1, values))
                    .high
                    - Bound::from(values[anchor].low)
            };
            limit = limit.max(reset);
        }
        limit
    }

    // Anchors are invariant and the sum of the pair cannot grow.
    // Starting at d*k + offset bounds either counter divided by d
    // by k + offset, including d = 0 where division gives zero. There
    // the sum is at most the offset, so a greater sum has d past zero.
    fn multiple(
        &self,
        divisor: usize,
        values: &[Bounds],
        products: &[ProductLimit],
    ) -> Option<Multiple> {
        if !self.resets.is_empty() {
            return None;
        }
        products
            .iter()
            .filter(|p| p.divisor.param == divisor)
            .filter_map(|p| {
                let offset = if p.product == self.first {
                    self.second
                } else if p.product == self.second {
                    self.first
                } else {
                    return None;
                };
                Some(Multiple {
                    less: p.divisor.less,
                    factor: Bound::from(p.high),
                    offset: Bound::from(values[offset].high?),
                })
            })
            .min_by_key(|multiple| multiple.factor + multiple.offset)
    }

    pub(in crate::solve) fn quotient(
        &self,
        starting: &PairBounds,
        index: usize,
        divisor: Divisor,
    ) -> Option<u64> {
        if index != self.first && index != self.second {
            return None;
        }
        let at = self.anchors.iter().position(|&a| a == divisor.param)?;
        let ceiling = &starting.ceilings[at];
        if ceiling.less != divisor.less {
            return None;
        }
        u64::try_from(ceiling.quotient).ok()
    }

    /// Each anchor with the least it can be where the pair's sum is
    /// `least` or more, where that is past nought: one more than what is
    /// taken off it to divide by, since the sum is past what it can be
    /// where that comes to nought.
    pub(crate) fn anchors_past<'a>(
        &'a self,
        starting: &'a PairBounds,
        least: Bound,
    ) -> impl Iterator<Item = (usize, u64)> + 'a {
        self.anchors
            .iter()
            .copied()
            .zip(&starting.ceilings)
            .filter(move |(_, ceiling)| ceiling.at_zero < least)
            .filter_map(|(anchor, ceiling)| Some((anchor, ceiling.less.checked_add(1)?)))
    }

    pub(crate) fn ceilings<'a>(
        &'a self,
        starting: &'a PairBounds,
    ) -> impl Iterator<Item = (usize, Bound)> + 'a {
        self.anchors
            .iter()
            .copied()
            .zip(starting.ceilings.iter().map(|v| v.difference))
            .filter(|&(_, limit)| limit < INFINITE / 2)
    }

    pub(in crate::solve) fn result(
        &self,
        terms: &[(usize, i32)],
        constant: Bound,
        starting: &PairBounds,
    ) -> Option<Bounds> {
        let &[(a, left), (b, right)] = terms else {
            return None;
        };
        if [a, b] != [self.first, self.second]
            || [Bound::from(left), Bound::from(right)] != [self.left, self.right]
        {
            return None;
        }
        let span = starting.span;
        let least = (span.low > -INFINITE)
            .then(|| span.low.checked_add(constant))
            .flatten();
        let most = (span.high < INFINITE)
            .then(|| span.high.checked_add(constant))
            .flatten();
        Some(super::super::walk::bounds_of(least, most))
    }

    pub(crate) fn difference(
        &self,
        starting: &PairBounds,
    ) -> Option<(Option<Bound>, Option<Bound>)> {
        let Span { low, high } = starting.span;
        let (low, high) = match (self.left, self.right) {
            (1, -1) => (low, high),
            (-1, 1) => (-high, -low),
            _ => return None,
        };
        Some((
            (low > -INFINITE).then_some(low),
            (high < INFINITE).then_some(high),
        ))
    }

    pub(crate) fn bounds(&self, starting: &PairBounds, a: Bounds, b: Bounds) -> (Bounds, Bounds) {
        (
            starting
                .span
                .operand(Span::scaled(b, self.right), self.left),
            starting
                .span
                .operand(Span::scaled(a, self.left), self.right),
        )
    }

    pub(in crate::solve) fn bound_ordered_parameters(
        &self,
        starting: &PairBounds,
        values: &mut [Bounds],
    ) {
        if !self.upper_only || self.left != -self.right {
            return;
        }
        let a = values[self.first];
        let b = values[self.second];
        if a.is_nothing() || b.is_nothing() {
            return;
        }
        let (first, second) = self.bounds(starting, a, b);
        values[self.first] = a.and(first);
        values[self.second] = b.and(second);
    }
}

fn potential_ratios(
    calls: &[Vec<Option<Moved>>],
    first: usize,
    second: usize,
) -> impl Iterator<Item = (i64, i64)> + '_ {
    let opposing = calls.iter().find_map(|call| {
        let [a, b] = [call[first]?, call[second]?];
        if a.param != first || b.param != second || !a.is_exact() || !b.is_exact() {
            return None;
        }
        coefficients(a.by, b.by).filter(|&(_, right)| right > 0)
    });
    let ordered = [(1, -1), (-1, 1)].into_iter().filter(move |&(a, _)| {
        let length = if a < 0 { first } else { second };
        calls
            .iter()
            .any(|call| call[length].is_some_and(|moved| moved.limit == OffsetLimit::AtLeast))
    });
    opposing.into_iter().chain(ordered)
}

fn change(moved: Option<Moved>, param: usize, coefficient: i64) -> Option<Bound> {
    let moved = moved?;
    if moved.param == CONSTANT && coefficient > 0 && moved.limit != OffsetLimit::AtLeast {
        return moved.by.checked_mul(Bound::from(coefficient));
    }
    if moved.param != param
        || (coefficient > 0 && moved.limit == OffsetLimit::AtLeast)
        || (coefficient < 0 && moved.limit == OffsetLimit::AtMost)
    {
        return None;
    }
    moved.by.checked_mul(Bound::from(coefficient))
}

impl Span {
    fn of_move(moved: Moved, scale: Bound, values: &[Bounds]) -> Self {
        let Some(shift) = moved
            .by
            .checked_mul(scale)
            .filter(|shift| (-INFINITE / 2..INFINITE / 2).contains(shift))
        else {
            return Self {
                low: -INFINITE,
                high: INFINITE,
            };
        };
        let offset = Self {
            low: shift,
            high: shift,
        };
        let initial = if moved.param == CONSTANT {
            Bounds::at(0)
        } else {
            let initial = values[moved.param];
            if initial.is_nothing() {
                Bounds::ANY
            } else {
                initial
            }
        };
        Self::scaled(initial, scale).plus(offset)
    }

    const fn plus(self, other: Self) -> Self {
        Self {
            low: if self.low == -INFINITE || other.low == -INFINITE {
                -INFINITE
            } else {
                self.low + other.low
            },
            high: if self.high == INFINITE || other.high == INFINITE {
                INFINITE
            } else {
                self.high + other.high
            },
        }
    }

    fn scaled(bounds: Bounds, scale: Bound) -> Self {
        let low = Bound::from(bounds.low) * scale;
        let high = bounds.high.map(|high| Bound::from(high) * scale);
        if scale < 0 {
            Self {
                low: high.unwrap_or(-INFINITE),
                high: low,
            }
        } else {
            Self {
                low,
                high: high.unwrap_or(INFINITE),
            }
        }
    }

    fn operand(self, other: Self, scale: Bound) -> Bounds {
        let low = if self.low == -INFINITE || other.high == INFINITE {
            -INFINITE
        } else {
            self.low - other.high
        };
        let high = if self.high == INFINITE || other.low == -INFINITE {
            INFINITE
        } else {
            self.high - other.low
        };
        let (low, high, divisor) = if scale < 0 {
            (-high, -low, -scale)
        } else {
            (low, high, scale)
        };
        super::super::walk::bounds_of(
            Some(-(-low).div_euclid(divisor)),
            Some(high.div_euclid(divisor)),
        )
    }
}

impl PairBounds {
    pub(in crate::solve) fn merge(
        self,
        stored: &mut Option<Self>,
        widen: Option<&Thresholds>,
    ) -> bool {
        let Some(old) = stored else {
            *stored = Some(self);
            return true;
        };
        let widen_bound = |old: Bound, found: Bound| {
            if found > old {
                widen.map_or(found, |limits| limits.relation(found))
            } else {
                old
            }
        };
        let low = -widen_bound(-old.span.low, -self.span.low);
        let high = widen_bound(old.span.high, self.span.high);
        let mut grew = Span { low, high } != old.span;
        old.span = Span { low, high };
        for (old, found) in old.ceilings.iter_mut().zip(self.ceilings) {
            // Two calls bounding quotients by different divisors bound neither.
            let (quotient, at_zero) = if old.less == found.less {
                (found.quotient, found.at_zero)
            } else {
                (INFINITE, INFINITE)
            };
            let next = Ceiling {
                difference: widen_bound(old.difference, found.difference),
                less: old.less,
                quotient: widen_bound(old.quotient, quotient),
                at_zero: widen_bound(old.at_zero, at_zero),
            };
            grew |= next != *old;
            *old = next;
        }
        grew
    }
}

fn coefficients(a: Bound, b: Bound) -> Option<(i64, i64)> {
    let a = i64::from(i32::try_from(a).ok()?);
    let b = i64::from(i32::try_from(b).ok()?);
    if a == 0 || b == 0 {
        return None;
    }
    let divisor = gcd(a.abs(), b.abs());
    Some((b.abs() / divisor, -(a * b.signum()) / divisor))
}

const fn gcd(mut left: i64, mut right: i64) -> i64 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}
