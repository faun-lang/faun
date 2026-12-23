//! A comparison that the ranges of its operands decide.
//!
//! A class bounds a value wherever it is read, and a shift down or a
//! conversion of a bounded value is bounded by what it reads. A choice
//! answers what its arms do, and an arm under `v < c` that answers `v`
//! answers below `c`. So a float clamped to 255.0 has a pattern at most
//! that one's, with no sign and no exponent field of all ones.
//!
//! A number compared with itself is decided whatever it is, and so is one
//! compared with a sum of the same terms written another way, such as
//! `(a + 1) + (b - 1)` with `a + (c - (c - b))`.
//!
//! What two sums share is dropped from their comparison and their
//! difference: `a + 1 < 2` is `a < 1`, and `(a + 3 * b) - 2 * b` is `a + b`.
//! The rounds of a loop written out hold many of these.

use rustc_hash::FxHashMap as HashMap;

use super::{
    Binary, Builder, Choice, Class, Direction, Op, Program, Relation, Simplify, ValueId, rewrite,
};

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

/// How many definitions a span or a sum is read back through.
const DEPTH: u8 = 4;

/// A constant plus values each taken some number of times, modulo 2^64.
#[derive(Default)]
struct LinearSum {
    constant: u64,
    terms: HashMap<ValueId, u64>,
}

/// A sum of values each taken some number of times, equal to what it was read
/// from modulo two to a width.
#[derive(Default)]
struct WrappingSum {
    constant: i128,
    terms: Vec<(ValueId, i128)>,
}

impl WrappingSum {
    fn add(&mut self, value: ValueId, times: i128) {
        match self.terms.iter_mut().find(|(term, _)| *term == value) {
            Some((_, taken)) => *taken += times,
            None => self.terms.push((value, times)),
        }
    }
}

impl Simplify<'_> {
    /// `left` less `right` at the class of `result`, without the terms they
    /// share, where one of them at most is left with another number.
    pub(super) fn without_shared_terms(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        [left, right]: [ValueId; 2],
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let Some(bits) = class.width().filter(|_| self.number(right).is_none()) else {
            return false;
        };
        let mut sum = WrappingSum::default();
        self.add_wrapping(source, (left, 1), bits, DEPTH, &mut sum);
        self.add_wrapping(source, (right, -1), bits, DEPTH, &mut sum);
        sum.terms.retain(|&(_, times)| times != 0);
        let times_two = |times: i128| times > 0 && times.count_ones() == 1;
        if sum.constant != 0
            || !matches!(sum.terms.len(), 1 | 2)
            || !sum.terms.iter().all(|&(_, times)| times_two(times))
            || !sum.terms.iter().any(|&(_, times)| times == 1)
            || sum.terms.iter().any(|&(term, _)| term == left)
            || (sum.terms.iter().any(|&(_, times)| times > 1) && self.uses[left.index()] > 1)
        {
            return false;
        }
        let work = class.down_to_zero();
        let mut terms = sum.terms.into_iter().map(|(term, times)| {
            let term = b.fit_word(work, rebuild.value(term));
            match u16::try_from(times.trailing_zeros()) {
                Ok(by @ 1..) => b.shift(work, Direction::Up, term, by),
                _ => term,
            }
        });
        let first = terms.next().expect("a term");
        let second = terms.next();
        drop(terms);
        let difference = second.map_or(first, |second| {
            b.binary_at(work, Binary::Add, first, second)
        });
        rebuild.stands_for(result, b.fit_word(class, difference));
        true
    }

    /// Two sums less the constant part they share, for a comparison that
    /// then has a sum fewer to compute.
    pub(super) fn without_shared_constant(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        relation: Relation,
        [left, right]: [ValueId; 2],
        result: ValueId,
    ) -> bool {
        if !matches!(relation, Relation::Less | Relation::Equal) {
            return false;
        }
        let source = rebuild.source();
        let sides = [left, right].map(|side| self.past_constant(source, side));
        let [(x, by_x), (y, by_y)] = sides;
        let shared = by_x.min(by_y);
        if shared == 0 {
            return false;
        }
        // Where both sides lose their sum, neither is computed for this. One
        // alone is only dropped where nothing else reads it.
        let read_here =
            |side: ValueId, value: Option<_>| value.is_none() || self.uses[side.index()] == 1;
        let one_alone = x.is_none() || y.is_none();
        if one_alone && !(read_here(left, x) && read_here(right, y)) {
            return false;
        }
        let rest = |b: &mut Builder, side: ValueId, value: Option<ValueId>, by: u64| match value {
            None => Some(b.constant(source.class(side).down_to_zero(), by - shared)),
            Some(value) if by == shared => Some(rebuild.value(value)),
            Some(_) => None,
        };
        let Some((left, right)) = rest(b, left, x, by_x).zip(rest(b, right, y, by_y)) else {
            return false;
        };
        rebuild.stands_for(result, b.compare(relation, left, right));
        true
    }

    /// `value` as a value and a constant added to it without wrapping, or as
    /// only a constant.
    fn past_constant(&self, source: &Program, value: ValueId) -> (Option<ValueId>, u64) {
        if let Some(number) = self.number(value) {
            return (None, number);
        }
        if let Some(Op::Binary {
            op: Binary::Add,
            left,
            right,
        }) = self.wrote.op(value)
            && self.sum_span(source, value, [left, right], DEPTH).is_some()
        {
            for (rest, by) in [(left, right), (right, left)] {
                if let Some(by) = self.number(by) {
                    return (Some(rest), by);
                }
            }
        }
        (Some(value), 0)
    }

    /// The span of `value`, the sum of `sides`, where no sum of theirs wraps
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

    /// Add `value` taken `times` times to `sum`, modulo two to the `bits`.
    /// Sums, differences and products by a constant are read `depth` deep,
    /// where they wrap no sooner than that.
    fn add_wrapping(
        &self,
        source: &Program,
        (value, times): (ValueId, i128),
        bits: u16,
        depth: u8,
        sum: &mut WrappingSum,
    ) {
        if let Some(number) = self.number(value) {
            sum.constant += times * i128::from(number);
            return;
        }
        let read = depth
            .checked_sub(1)
            .filter(|_| {
                source.class(value).width().is_some_and(|own| own >= bits)
                    && times.unsigned_abs() < 1 << 32
            })
            .zip(self.wrote.op(value));
        let Some((depth, op)) = read else {
            sum.add(value, times);
            return;
        };
        if let Op::Binary {
            op: op @ (Binary::Add | Binary::Sub),
            left,
            right,
        } = op
        {
            let right_times = if op == Binary::Add { times } else { -times };
            self.add_wrapping(source, (left, times), bits, depth, sum);
            self.add_wrapping(source, (right, right_times), bits, depth, sum);
        } else if let Some((of, by)) = self.multiplied(op) {
            self.add_wrapping(source, (of, times * by), bits, depth, sum);
        } else {
            sum.add(value, times);
        }
    }

    /// What `op` multiplies, and the number under 2^16 it does so by.
    fn multiplied(&self, op: Op) -> Option<(ValueId, i128)> {
        let (of, by) = match op {
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } => match self.number(left) {
                Some(by) => (right, by),
                None => (left, self.number(right)?),
            },
            Op::Shift {
                direction: Direction::Up,
                value,
                by: by @ ..16,
            } => (value, 1 << by),
            _ => return None,
        };
        (by < 1 << 16).then_some((of, i128::from(by)))
    }

    /// What a comparison answers for every value its operands can be.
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

    /// Whether `left` and `right` are the same number: each the same
    /// constant plus the same values taken the same number of times, modulo
    /// the word. Every sum and difference read is exact or wraps at the
    /// word, so each number is its terms modulo the word, and both are held
    /// in a word.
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

    /// Add `value` taken `times` times to `sum`, reading its sums and
    /// differences `depth` deep: whether it is a number a word holds.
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
