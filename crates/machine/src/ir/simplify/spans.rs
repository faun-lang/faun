//! A comparison that the ranges of its operands decide.
//!
//! A class bounds a value wherever it is read, and a shift down or a
//! conversion of a bounded value is bounded by what it reads. A choice
//! answers what its arms do, and an arm under `v < c` that answers `v`
//! answers below `c`. So a float clamped to 255.0 has a pattern at most
//! that one's, with no sign and no exponent field of all ones.

use super::{Choice, Class, Direction, Op, Program, Relation, Simplify, ValueId};

/// The least and greatest a value can be.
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

    /// What both spans allow.
    fn within(self, other: Self) -> Self {
        Self {
            low: self.low.max(other.low),
            high: self.high.min(other.high),
        }
    }

    /// What either span allows.
    fn or(self, other: Self) -> Self {
        Self {
            low: self.low.min(other.low),
            high: self.high.max(other.high),
        }
    }

    /// The span, where it says anything and is not empty.
    fn known(self) -> Option<Self> {
        (self.low <= self.high && (self.low, self.high) != (0, u64::MAX)).then_some(self)
    }
}

/// How many definitions a span is read back through.
const DEPTH: u8 = 4;

impl Simplify<'_> {
    /// What a comparison answers for every value its operands can be.
    pub(super) fn decided(
        &self,
        source: &Program,
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> Option<u64> {
        let left = self.span(source, left, DEPTH)?;
        let right = self.span(source, right, DEPTH)?;
        match relation {
            Relation::Less if left.high < right.low => Some(1),
            Relation::Less if left.low >= right.high => Some(0),
            Relation::Equal if left.high < right.low || right.high < left.low => Some(0),
            _ => None,
        }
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

    /// The span of `value` by what its definition reads.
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
            // A conversion keeps the low bits its class holds, so it takes
            // nothing off a value its class already holds.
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
            Op::If { .. } => {
                let Choice { test, yes, no } = self.wrote.scalar_choice(source, value)?;
                let yes = self.span_under(source, yes, test, true, depth)?;
                let no = self.span_under(source, no, test, false, depth)?;
                Some(yes.or(no))
            }
            _ => None,
        }
    }

    /// The span of `value` where `test` answered `held`. A comparison
    /// tested against zero holds where the test does not.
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
