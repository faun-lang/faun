//! Read the standard's total order from its canonicalization and rank.

use std::cmp::Ordering;

use super::{Binary, Builder, Class, Exit, Format, Op, Program, Relation, ValueId, Wrote, rewrite};

#[derive(Clone, Copy)]
struct Choice {
    test: ValueId,
    yes: ValueId,
    no: ValueId,
}

#[derive(Clone, Copy)]
struct Patterns {
    format: Format,
    sign: u64,
    infinity: u64,
}

impl Patterns {
    const fn from_sign(sign: u64) -> Option<Self> {
        let (format, infinity) = match sign {
            0x8000_0000 => (Format::Binary32, 0x7f80_0000),
            0x8000_0000_0000_0000 => (Format::Binary64, 0x7ff0_0000_0000_0000),
            _ => return None,
        };
        Some(Self {
            format,
            sign,
            infinity,
        })
    }

    const fn nan(self) -> u64 {
        self.infinity | ((self.sign - self.infinity) / 2)
    }

    const fn class(self) -> Class {
        Class::fixed(self.format.bits())
    }
}

#[derive(Clone, Copy)]
struct Rank {
    patterns: Patterns,
    raw: ValueId,
}

#[derive(Clone, Copy)]
struct Test {
    value: ValueId,
    threshold: u64,
}

#[derive(Clone, Copy)]
enum Predicate {
    Less,
    Equal,
    Greater,
    AtLeast,
    Different,
    AtMost,
}

impl Predicate {
    const fn from_results(results: [bool; 3]) -> Option<Self> {
        Some(match results {
            [true, false, false] => Self::Less,
            [false, true, false] => Self::Equal,
            [false, false, true] => Self::Greater,
            [false, true, true] => Self::AtLeast,
            [true, false, true] => Self::Different,
            [true, true, false] => Self::AtMost,
            _ => return None,
        })
    }

    const fn reversed(self) -> Self {
        match self {
            Self::Less => Self::Greater,
            Self::Greater => Self::Less,
            Self::AtLeast => Self::AtMost,
            Self::AtMost => Self::AtLeast,
            Self::Equal | Self::Different => self,
        }
    }

    const fn positive(self) -> (Self, bool) {
        match self {
            Self::AtLeast => (Self::Less, true),
            Self::Different => (Self::Equal, true),
            Self::AtMost => (Self::Greater, true),
            _ => (self, false),
        }
    }
}

impl Wrote {
    pub(super) fn float_order(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        relation: Relation,
        operands: [ValueId; 2],
    ) -> Option<ValueId> {
        let source = rebuild.source();
        let (test, [left, right]) = self.tested_order(source, relation, operands)?;
        let a = self.rank(source, left);
        let c = self.rank(source, right);
        Some(match (a, c) {
            (Some(a), Some(c)) if a.patterns.format == c.patterns.format => {
                let left = a.key(rebuild, b);
                let right = c.key(rebuild, b);
                compare(b, test, left, right)
            }
            (Some(a), None) => a.constant(rebuild, b, test, self.number(right)?),
            (None, Some(c)) => c.constant(rebuild, b, test.reversed(), self.number(left)?),
            _ => return None,
        })
    }

    fn tested_order(
        &self,
        source: &Program,
        relation: Relation,
        operands: [ValueId; 2],
    ) -> Option<(Predicate, [ValueId; 2])> {
        if relation == Relation::Less {
            return Some((Predicate::Less, operands));
        }
        if relation != Relation::Equal {
            return None;
        }
        Some(
            self.order_tag(source, operands)
                .or_else(|| self.order_tag(source, [operands[1], operands[0]]))
                .unwrap_or((Predicate::Equal, operands)),
        )
    }

    fn order_tag(
        &self,
        source: &Program,
        [order, tag]: [ValueId; 2],
    ) -> Option<(Predicate, [ValueId; 2])> {
        let expected = self.number(tag)?;
        let Choice { test, yes, no } = self.scalar_choice(source, order)?;
        let Op::Compare {
            relation: Relation::Less,
            left,
            right,
        } = self.0[test.index()]?.0
        else {
            return None;
        };
        let Choice {
            test,
            yes: equal,
            no: greater,
        } = self.scalar_choice(source, no)?;
        let equal_test = self.0[test.index()]?.0;
        if equal_test
            != (Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            })
            && equal_test
                != (Op::Compare {
                    relation: Relation::Equal,
                    left: right,
                    right: left,
                })
        {
            return None;
        }
        let truth = [yes, equal, greater].map(|tag| self.number(tag).map(|tag| tag == expected));
        let [Some(less), Some(equal), Some(greater)] = truth else {
            return None;
        };
        Some((
            Predicate::from_results([less, equal, greater])?,
            [left, right],
        ))
    }

    fn scalar_choice(&self, source: &Program, value: ValueId) -> Option<Choice> {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = self.0[value.index()]?.0
        else {
            return None;
        };
        let output = |region| {
            let end = source.region(region).terminator?;
            let &[value] = source.values(end.values) else {
                return None;
            };
            (end.exit == Exit::Yield).then_some(value)
        };
        Some(Choice {
            test: condition,
            yes: output(then_region)?,
            no: output(else_region)?,
        })
    }

    fn rank(&self, source: &Program, value: ValueId) -> Option<Rank> {
        let Choice { test, yes, no } = self.scalar_choice(source, value)?;
        let rank = self
            .rank_arms(source, test, [yes, no], [false, true, true])
            .or_else(|| self.rank_arms(source, test, [no, yes], [true, false, false]))?;
        (source.class(value).width() == Some(rank.patterns.format.bits())).then_some(rank)
    }

    fn rank_arms(
        &self,
        source: &Program,
        test: ValueId,
        [negative, positive]: [ValueId; 2],
        truth: [bool; 3],
    ) -> Option<Rank> {
        let Op::Binary {
            op: Binary::Monus | Binary::Sub,
            left,
            right: seen,
        } = self.0[negative.index()]?.0
        else {
            return None;
        };
        let Op::Binary {
            op: Binary::Add | Binary::Or | Binary::Xor,
            left: a,
            right: c,
        } = self.0[positive.index()]?.0
        else {
            return None;
        };
        let sign = if a == seen {
            c
        } else if c == seen {
            a
        } else {
            return None;
        };
        let patterns = Patterns::from_sign(self.number(sign)?)?;
        if self.number(left)? != patterns.format.greatest()
            || source.class(negative).width()? < patterns.format.bits() - 1
            || source.class(positive).width()? < patterns.format.bits()
        {
            return None;
        }
        let sign_test = Test {
            value: seen,
            threshold: patterns.sign,
        };
        self.proves(source, test, sign_test, truth)?;
        self.observed_rank(source, seen, patterns)
    }

    fn observed_rank(&self, source: &Program, seen: ValueId, patterns: Patterns) -> Option<Rank> {
        let Choice { test, yes, no } = self.scalar_choice(source, seen)?;
        let (raw, truth) = if self.number(no) == Some(patterns.nan()) {
            (yes, [true, true, false])
        } else if self.number(yes) == Some(patterns.nan()) {
            (no, [false, false, true])
        } else {
            return None;
        };
        let magnitude = self.tested_magnitude(source, test, raw, patterns, 8)?;
        self.proves(
            source,
            test,
            Test {
                value: magnitude,
                threshold: patterns.infinity,
            },
            truth,
        )?;
        Some(Rank { patterns, raw })
    }

    fn tested_magnitude(
        &self,
        source: &Program,
        value: ValueId,
        raw: ValueId,
        patterns: Patterns,
        depth: u8,
    ) -> Option<ValueId> {
        let depth = depth.checked_sub(1)?;
        let Op::Compare { left, right, .. } = self.0[value.index()]?.0 else {
            let Choice { test, .. } = self.scalar_choice(source, value)?;
            return self.tested_magnitude(source, test, raw, patterns, depth);
        };
        for (magnitude, limit) in [(left, right), (right, left)] {
            if self.number(limit) == Some(patterns.infinity)
                && source.class(magnitude).width() == Some(patterns.format.bits() - 1)
                && matches!(self.0[magnitude.index()]?.0, Op::Convert { value } if value == raw)
                && source
                    .class(raw)
                    .width()
                    .is_some_and(|bits| bits <= patterns.format.bits())
            {
                return Some(magnitude);
            }
        }
        // The zero test of a boolean match still refers to the same comparison.
        let inner = if self.number(right) == Some(0) {
            left
        } else {
            return None;
        };
        self.tested_magnitude(source, inner, raw, patterns, depth)
    }

    fn proves(&self, source: &Program, at: ValueId, test: Test, truth: [bool; 3]) -> Option<()> {
        let orders = [Ordering::Less, Ordering::Equal, Ordering::Greater];
        orders
            .into_iter()
            .zip(truth)
            .all(|(order, expected)| {
                self.test_value(source, at, test, order, 8)
                    .is_some_and(|value| (value != 0) == expected)
            })
            .then_some(())
    }

    fn test_value(
        &self,
        source: &Program,
        at: ValueId,
        test: Test,
        order: Ordering,
        depth: u8,
    ) -> Option<u64> {
        let depth = depth.checked_sub(1)?;
        if let Some(number) = self.number(at) {
            return Some(number);
        }
        if let Some(Choice {
            test: condition,
            yes,
            no,
        }) = self.scalar_choice(source, at)
        {
            let holds = self.test_value(source, condition, test, order, depth)? != 0;
            return self.test_value(source, if holds { yes } else { no }, test, order, depth);
        }
        let Op::Compare {
            relation,
            left,
            right,
        } = self.0[at.index()]?.0
        else {
            return None;
        };
        let compared = if left == test.value && self.number(right) == Some(test.threshold) {
            order
        } else if right == test.value && self.number(left) == Some(test.threshold) {
            order.reverse()
        } else {
            let left = self.test_value(source, left, test, order, depth)?;
            let right = self.test_value(source, right, test, order, depth)?;
            left.cmp(&right)
        };
        Some(u64::from(match relation {
            Relation::Less => compared.is_lt(),
            Relation::Equal => compared.is_eq(),
            Relation::FloatNotAbove(_) => return None,
        }))
    }
}

impl Rank {
    fn key(self, rebuild: &rewrite::Rebuild<'_>, b: &mut Builder) -> ValueId {
        let patterns = self.patterns;
        let class = patterns.class();
        let raw = b.convert(class, rebuild.value(self.raw));
        let magnitude = Class::fixed(patterns.format.bits() - 1);
        let cutoff = b.constant(magnitude, patterns.infinity + 1);
        let positive_bits = b.convert(magnitude, raw);
        let is_number = b.compare(Relation::Less, positive_bits, cutoff);
        let observed = b.if_(
            is_number,
            &[class],
            |b| b.yield_(&[raw]),
            |b| {
                let nan = b.constant(class, patterns.nan());
                b.yield_(&[nan]);
            },
        )[0];
        patterns.number_key(b, observed)
    }

    fn constant(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        test: Predicate,
        constant: u64,
    ) -> ValueId {
        let patterns = self.patterns;
        let value = b.convert(patterns.class(), rebuild.value(self.raw));
        let result = match test {
            Predicate::Less | Predicate::AtLeast => patterns.below(b, value, constant),
            Predicate::Equal | Predicate::Different => patterns.equal(b, value, constant),
            Predicate::Greater | Predicate::AtMost => {
                patterns.below(b, value, constant.saturating_add(1))
            }
        };
        match test {
            Predicate::AtLeast | Predicate::Different | Predicate::Greater => invert(b, result),
            _ => result,
        }
    }
}

impl Patterns {
    fn number_key(self, b: &mut Builder, raw: ValueId) -> ValueId {
        let class = self.class();
        let sign_test = b.constant(Class::Bounded(barb::Bounds::at(self.sign)), self.sign);
        let nonnegative = b.compare(Relation::Less, raw, sign_test);
        b.if_(
            nonnegative,
            &[class],
            |b| {
                let sign = b.constant(class, self.sign);
                let key = b.binary(Binary::Xor, raw, sign);
                b.yield_(&[key]);
            },
            |b| {
                let all = b.constant(class, self.format.greatest());
                let key = b.binary(Binary::Xor, raw, all);
                b.yield_(&[key]);
            },
        )[0]
    }

    fn is_nan(self, b: &mut Builder, value: ValueId) -> ValueId {
        let doubled = b.binary_at(Class::fixed(64), Binary::Add, value, value);
        let doubled = b.convert(self.class(), doubled);
        let infinity = b.constant(self.class(), self.infinity * 2);
        b.compare(Relation::Less, infinity, doubled)
    }

    fn equal(self, b: &mut Builder, value: ValueId, rank: u64) -> ValueId {
        if rank == self.sign | self.nan() {
            return self.is_nan(b, value);
        }
        if !(self.sign - self.infinity - 1..=self.sign + self.infinity).contains(&rank) {
            return b.constant(Class::Word, 0);
        }
        let raw = if rank < self.sign {
            self.format.greatest() - rank
        } else {
            rank - self.sign
        };
        let raw = b.constant(self.class(), raw);
        b.compare(Relation::Equal, value, raw)
    }

    fn below(self, b: &mut Builder, value: ValueId, rank: u64) -> ValueId {
        if rank < self.sign - self.infinity {
            return b.constant(Class::Word, 0);
        }
        if rank > self.sign | self.nan() {
            return b.constant(Class::Word, 1);
        }
        if rank > self.sign + self.infinity {
            let nan = self.is_nan(b, value);
            return invert(b, nan);
        }
        // Negative ranks run backwards. Positive ranks add a second interval.
        let first = self.sign.max(self.format.greatest() - (rank - 1));
        let negative = self.interval(b, value, first);
        if rank <= self.sign {
            return negative;
        }
        let limit = b.constant(self.class(), rank - self.sign);
        let positive = b.compare(Relation::Less, value, limit);
        b.binary(Binary::Or, negative, positive)
    }

    fn interval(self, b: &mut Builder, value: ValueId, first: u64) -> ValueId {
        let start = b.constant(self.class(), first);
        let offset = if first == self.sign {
            b.binary(Binary::Xor, value, start)
        } else {
            let difference = b.binary_at(Class::fixed(64), Binary::Sub, value, start);
            b.convert(self.class(), difference)
        };
        let len = b.constant(self.class(), self.sign + self.infinity - first + 1);
        b.compare(Relation::Less, offset, len)
    }
}

fn invert(b: &mut Builder, value: ValueId) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    b.compare(Relation::Equal, value, zero)
}

fn compare(b: &mut Builder, test: Predicate, left: ValueId, right: ValueId) -> ValueId {
    let (test, negate) = test.positive();
    let result = match test {
        Predicate::Less => b.compare(Relation::Less, left, right),
        Predicate::Equal => b.compare(Relation::Equal, left, right),
        Predicate::Greater => b.compare(Relation::Less, right, left),
        _ => unreachable!("a positive predicate"),
    };
    if negate { invert(b, result) } else { result }
}
