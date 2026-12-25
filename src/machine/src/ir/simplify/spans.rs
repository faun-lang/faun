//! Decides comparisons from the ranges of their operands.
//!
//! A class bounds a value everywhere it is read. The result of shifting a
//! bounded value down, or of converting it, is bounded too. A choice has a
//! range that covers both of its arms, and an arm under `v < c` that yields `v`
//! yields less than `c`. For example, a float clamped to 255.0 has a bit
//! pattern of at most that of 255.0, so its sign bit is clear and its exponent
//! isn't all ones.
//!
//! Comparing a number with itself needs no range. The same goes for a number
//! compared with a sum of the same terms written differently, such as
//! `(a + 1) + (b - 1)` and `a + (c - (c - b))`.

use rustc_hash::FxHashMap as HashMap;

use super::{Binary, Choice, Class, Direction, Op, Program, Relation, Simplify, ValueId};

/// The least and the greatest that a value can be.
#[derive(Clone, Copy)]
struct Span {
    low: u64,
    high: u64,
}

impl Span {
    const ANYTHING: Self = Self {
        low: 0,
        high: u64::MAX,
    };

    const fn only(number: u64) -> Self {
        Self {
            low: number,
            high: number,
        }
    }

    /// Returns the numbers that are in both spans.
    fn within(self, other: Self) -> Self {
        Self {
            low: self.low.max(other.low),
            high: self.high.min(other.high),
        }
    }

    /// Returns the smallest span that covers both.
    fn or(self, other: Self) -> Self {
        Self {
            low: self.low.min(other.low),
            high: self.high.max(other.high),
        }
    }

    /// Returns the span, unless it is empty or allows every number.
    fn known(self) -> Option<Self> {
        (self.low <= self.high && (self.low, self.high) != (0, u64::MAX)).then_some(self)
    }
}

/// The most definitions to follow back when finding a span or a sum.
const DEPTH: u8 = 4;

/// A constant plus values each taken some number of times, modulo 2^64.
#[derive(Default)]
struct LinearSum {
    constant: u64,
    terms: HashMap<ValueId, u64>,
}

impl Simplify<'_> {
    /// Returns the span of `value`, the sum of `sides`, if the sum can't wrap
    /// at its class.
    fn sum_span(
        &self,
        source: &Program,
        value: ValueId,
        sides: [ValueId; 2],
        depth: u8,
    ) -> Option<Span> {
        let bits = source.class(value).width()?;
        let [left, right] = sides.map(|side| self.span(source, side, depth));
        let (left, right) = left.zip(right)?;
        let high = left.high.checked_add(right.high)?;
        let most = u64::MAX.checked_shr(u32::from(64 - bits)).unwrap_or(0);
        (high <= most).then_some(Span {
            low: left.low + right.low,
            high,
        })
    }

    /// Returns the answer of a comparison, if it is the same for every value
    /// that its operands can have.
    pub(super) fn decided(
        &self,
        source: &Program,
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> Option<u64> {
        if matches!(relation, Relation::Equal | Relation::Less)
            && (left == right || self.same_sum(source, left, right))
        {
            return Some(u64::from(relation == Relation::Equal));
        }
        let left = self.span(source, left, DEPTH)?;
        let right = self.span(source, right, DEPTH)?;
        match relation {
            Relation::Less if left.high < right.low => Some(1),
            Relation::Less if left.low >= right.high => Some(0),
            Relation::Equal if left.high < right.low || right.high < left.low => Some(0),
            _ => None,
        }
    }

    /// Returns whether `left` and `right` are the same number. They are if both
    /// have the same constant and the same values, each added the same number
    /// of times, modulo the word.
    ///
    /// Every sum and difference that is followed is exact or wraps at the word,
    /// so it equals its terms modulo the word. Both numbers fit in a word.
    fn same_sum(&self, source: &Program, left: ValueId, right: ValueId) -> bool {
        let mut sum = LinearSum::default();
        if !(self.summed(source, left, 1, DEPTH, &mut sum)
            && self.summed(source, right, 1u64.wrapping_neg(), DEPTH, &mut sum))
        {
            return false;
        }
        let kept = match self.word.bits() {
            bits @ ..64 => (1 << bits) - 1,
            _ => u64::MAX,
        };
        sum.constant & kept == 0 && sum.terms.values().all(|times| times & kept == 0)
    }

    /// Adds `value` to `sum`, `times` times, following its sums and differences
    /// `depth` deep. Returns false if some part doesn't fit in a word.
    fn summed(
        &self,
        source: &Program,
        value: ValueId,
        times: u64,
        depth: u8,
        sum: &mut LinearSum,
    ) -> bool {
        if !source.class(value).fits(Class::Word, self.word) {
            return false;
        }
        if let Some(number) = self.number(value) {
            sum.constant = sum.constant.wrapping_add(times.wrapping_mul(number));
            return true;
        }
        if let Some(depth) = depth.checked_sub(1)
            && let Some(Op::Binary {
                op: op @ (Binary::Add | Binary::Sub),
                left,
                right,
            }) = self.wrote.op(value)
        {
            let right_times = match op {
                Binary::Sub => times.wrapping_neg(),
                _ => times,
            };
            return self.summed(source, left, times, depth, sum)
                && self.summed(source, right, right_times, depth, sum);
        }
        let taken = sum.terms.entry(value).or_insert(0);
        *taken = taken.wrapping_add(times);
        true
    }

    fn span(&self, source: &Program, value: ValueId, depth: u8) -> Option<Span> {
        if let Some(number) = self.number(value) {
            return Some(Span::only(number));
        }
        let class = source.class(value);
        let declared = match class {
            Class::Bounded(facts) if !class.wraps() => facts.high.map(|high| Span {
                low: facts.low,
                high,
            }),
            _ => None,
        };
        let read = depth
            .checked_sub(1)
            .and_then(|depth| self.read_span(source, value, depth));
        match (declared, read) {
            (Some(declared), Some(read)) => Some(declared.within(read)),
            (span, None) | (None, span) => span,
        }
    }

    /// Returns the span of `value` that follows from the instruction that
    /// writes it.
    fn read_span(&self, source: &Program, value: ValueId, depth: u8) -> Option<Span> {
        let class = source.class(value);
        match self.wrote.op(value)? {
            Op::Shift {
                direction: Direction::Down,
                value,
                by,
            } => {
                let Span { low, high } = self.span(source, value, depth)?;
                Some(Span {
                    low: low.checked_shr(by.into()).unwrap_or(0),
                    high: high.checked_shr(by.into()).unwrap_or(0),
                })
            }
            // A conversion keeps the low bits that fit its class, so a value
            // that already fits is unchanged.
            Op::Convert { value } if matches!(class, Class::Bounded(_) | Class::Word) => {
                let Span { low, high } = self.span(source, value, depth)?;
                let kept = match class.width() {
                    Some(bits) if bits < 64 => (1 << bits) - 1,
                    _ => u64::MAX,
                };
                Some(Span {
                    low: if high <= kept { low } else { 0 },
                    high: high.min(kept),
                })
            }
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } => self.sum_span(source, value, [left, right], depth),
            Op::If { .. } => {
                let Choice { test, yes, no } = self.wrote.scalar_choice(source, value)?;
                let yes = self.span_under(source, yes, test, true, depth)?;
                let no = self.span_under(source, no, test, false, depth)?;
                Some(yes.or(no))
            }
            _ => None,
        }
    }

    /// Returns the span of `value` where `test` has the answer `held`. If
    /// `test` only compares another comparison with zero, that one has the
    /// opposite answer.
    fn span_under(
        &self,
        source: &Program,
        value: ValueId,
        mut test: ValueId,
        mut held: bool,
        depth: u8,
    ) -> Option<Span> {
        let span = self.span(source, value, depth).unwrap_or(Span::ANYTHING);
        while let Some((refuted, 0)) = self.wrote.equals_constant(test) {
            test = refuted;
            held = !held;
        }
        let Some(Op::Compare {
            relation: Relation::Less,
            left,
            right,
        }) = self.wrote.op(test)
        else {
            return span.known();
        };
        let guard = match (self.number(left), self.number(right)) {
            (None, Some(limit)) if left == value && held => Span {
                low: 0,
                high: limit.checked_sub(1)?,
            },
            (None, Some(limit)) if left == value => Span {
                low: limit,
                high: u64::MAX,
            },
            (Some(limit), None) if right == value && held => Span {
                low: limit.checked_add(1)?,
                high: u64::MAX,
            },
            (Some(limit), None) if right == value => Span {
                low: 0,
                high: limit,
            },
            _ => Span::ANYTHING,
        };
        span.within(guard).known()
    }
}
