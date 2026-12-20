//! Read the standard's total order from its canonicalization and rank.

use std::cmp::Ordering;

use super::super::{Exit, contract::Effects};
use super::{
    Binary, Builder, Choice, Class, Format, Op, Program, Relation, ValueId, Wrote, rewrite,
};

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
enum Encoding {
    /// The target compares the float itself.
    Native,
    NonnegativeOrNan,
    General,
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

#[derive(Clone, Copy)]
struct Arguments<'a> {
    params: &'a [ValueId],
    args: &'a [ValueId],
}

#[derive(Clone, Copy)]
enum Comparison {
    Varying(Rank, Predicate, Rank),
    Constant(Rank, Predicate, u64),
}

impl Wrote<'_> {
    pub(super) fn float_order(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        relation: Relation,
        operands: [ValueId; 2],
    ) -> Option<ValueId> {
        let comparison = self.rank_comparison(rebuild.source(), relation, operands)?;
        Some(self.compared(rebuild, b, comparison))
    }

    /// A choice among constants by the order of two floats, as a branch on
    /// the order's tag taken where the tag is worked out leaves it: the
    /// choice of one constant or the other by one comparison.
    pub(super) fn float_choice(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        order: ValueId,
    ) -> Option<ValueId> {
        let source = rebuild.source();
        let class = source.class(order);
        let (leaves, operands) = self.order_leaves(source, order)?;
        let [first, ..] = leaves;
        let other = leaves.into_iter().find(|&leaf| leaf != first)?;
        if leaves.iter().any(|&leaf| leaf != first && leaf != other) {
            return None;
        }
        let test = Predicate::from_results(leaves.map(|leaf| leaf == first))?;
        let comparison = self.ranked(source, test, operands, None)?;
        let holds = self.compared(rebuild, b, comparison);
        Some(
            b.if_(
                holds,
                &[class],
                |b| {
                    let chosen = b.constant(class, first);
                    b.yield_(&[chosen]);
                },
                |b| {
                    let chosen = b.constant(class, other);
                    b.yield_(&[chosen]);
                },
            )[0],
        )
    }

    /// Whether a comparison of two floats' ranks holds, written in place of
    /// the ranks.
    fn compared(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        comparison: Comparison,
    ) -> ValueId {
        let source = rebuild.source();
        match comparison {
            Comparison::Varying(a, test, c) => {
                let native = self.native(source, a) && self.native(source, c);
                a.varying(rebuild, b, test, c, native)
            }
            Comparison::Constant(a, test, limit) => {
                // An instruction leaves its float in a float register.
                // Elsewhere a pattern proved nonnegative or NaN is tested
                // by one comparison of words, as cheap as one of floats.
                let encoding = if self.native(source, a) && self.float_result(a) {
                    Encoding::Native
                } else if self.nonnegative_or_nan(source, a) {
                    Encoding::NonnegativeOrNan
                } else if self.native(source, a) {
                    Encoding::Native
                } else {
                    Encoding::General
                };
                a.constant(rebuild, b, test, limit, encoding)
            }
        }
    }

    /// Whether the target compares `rank`'s float itself: it says so, or
    /// the float is the result of an instruction.
    fn native(&self, source: &Program, rank: Rank) -> bool {
        let bits = rank.patterns.format.bits();
        bits <= source.compared_floats || (bits <= source.word().bits() && self.float_result(rank))
    }

    fn float_result(&self, rank: Rank) -> bool {
        matches!(self.op(rank.raw), Some(Op::Float { float, .. }) if float.format == rank.patterns.format)
    }

    // Inlining can leave either the three-way order or just its
    // unsigned rank in a shared helper. Look through one call at each
    // level, without walking an arbitrary (possibly cyclic) call graph.
    fn returned<'a>(
        &self,
        source: &'a Program,
        value: ValueId,
    ) -> (ValueId, Option<Arguments<'a>>) {
        if let Some(Op::Call { function, args, .. }) = self.op(value)
            && let f = source.function(function)
            && f.contract.effects == Effects::Inert
            && let Some(body) = f.body()
            && let region = source.region(body)
            && region.terminator.is_some_and(|t| t.exit == Exit::Return)
            && let &[returned] = source.outgoing(body)
        {
            let arguments = Arguments {
                params: source.values(region.params),
                args: source.values(args),
            };
            return (returned, Some(arguments));
        }
        (value, None)
    }

    fn rank_comparison(
        &self,
        source: &Program,
        relation: Relation,
        operands: [ValueId; 2],
    ) -> Option<Comparison> {
        if relation == Relation::Equal {
            for [order, tag] in [operands, [operands[1], operands[0]]] {
                let (order, arguments) = self.returned(source, order);
                if let Some((test, values)) = self.order_tag(source, [order, tag]) {
                    return self.ranked(source, test, values, arguments);
                }
            }
        }
        let test = match relation {
            Relation::Less => Predicate::Less,
            Relation::Equal => Predicate::Equal,
            Relation::FloatNotAbove(_) => return None,
        };
        self.ranked(source, test, operands, None)
    }

    fn ranked(
        &self,
        source: &Program,
        test: Predicate,
        [left, right]: [ValueId; 2],
        arguments: Option<Arguments<'_>>,
    ) -> Option<Comparison> {
        let rank = |v| self.rank(source, v, arguments);
        Some(match (rank(left), rank(right)) {
            (Some(a), Some(c)) if a.patterns.format == c.patterns.format => {
                Comparison::Varying(a, test, c)
            }
            (Some(a), None) => Comparison::Constant(a, test, self.number(right)?),
            (None, Some(c)) => Comparison::Constant(c, test.reversed(), self.number(left)?),
            _ => return None,
        })
    }

    fn nonnegative_or_nan(&self, source: &Program, rank: Rank) -> bool {
        let Some(Choice { test, yes, no }) = self.scalar_choice(source, rank.raw) else {
            return false;
        };
        let Some(Op::Compare {
            relation,
            left,
            right,
        }) = self.op(test)
        else {
            return false;
        };
        let Some(Comparison::Constant(value, predicate, limit)) =
            self.rank_comparison(source, relation, [left, right])
        else {
            return false;
        };
        let sign = rank.patterns.sign;
        // The first rank above -0 is +0. A non-strict guard must
        // already start at +0 to exclude the negative zero encoding.
        let (pass, fallback) = match predicate {
            Predicate::Greater if limit >= sign - 1 => (yes, no),
            Predicate::AtLeast if limit >= sign => (yes, no),
            Predicate::Less if limit >= sign => (no, yes),
            Predicate::AtMost if limit >= sign - 1 => (no, yes),
            _ => return false,
        };
        value.patterns.format == rank.patterns.format
            && pass == value.raw
            && self.number(fallback).is_some_and(|bits| bits < sign)
    }

    fn order_tag(
        &self,
        source: &Program,
        [order, tag]: [ValueId; 2],
    ) -> Option<(Predicate, [ValueId; 2])> {
        let expected = self.number(tag)?;
        let (leaves, operands) = self.order_leaves(source, order)?;
        Some((
            Predicate::from_results(leaves.map(|leaf| leaf == expected))?,
            operands,
        ))
    }

    /// The constants `order` is where one value is less than, equal to or
    /// greater than another, and the two.
    fn order_leaves(&self, source: &Program, order: ValueId) -> Option<([u64; 3], [ValueId; 2])> {
        let Choice { test, yes, no } = self.scalar_choice(source, order)?;
        let Op::Compare {
            relation: Relation::Less,
            left,
            right,
        } = self.op(test)?
        else {
            return None;
        };
        let Choice {
            test,
            yes: equal,
            no: greater,
        } = self.scalar_choice(source, no)?;
        let equal_test = self.op(test)?;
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
        let [Some(less), Some(equal), Some(greater)] =
            [yes, equal, greater].map(|tag| self.number(tag))
        else {
            return None;
        };
        Some(([less, equal, greater], [left, right]))
    }

    fn rank(
        &self,
        source: &Program,
        value: ValueId,
        arguments: Option<Arguments<'_>>,
    ) -> Option<Rank> {
        let (value, inner) = self.returned(source, value);
        let Choice { test, yes, no } = self.scalar_choice(source, value)?;
        let mut rank = self
            .rank_arms(source, test, [yes, no], [false, true, true])
            .or_else(|| self.rank_arms(source, test, [no, yes], [true, false, false]))?;
        // Only raw parameters can cross the call. A computation inside
        // the helper would have to be reproduced in the caller.
        for Arguments { params, args } in inner.into_iter().chain(arguments) {
            let at = params.iter().position(|&p| p == rank.raw)?;
            rank.raw = *args.get(at)?;
        }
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
        } = self.op(negative)?
        else {
            return None;
        };
        let Op::Binary {
            op: Binary::Add | Binary::Or | Binary::Xor,
            left: a,
            right: c,
        } = self.op(positive)?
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
        let Op::Compare { left, right, .. } = self.op(value)? else {
            let Choice { test, .. } = self.scalar_choice(source, value)?;
            return self.tested_magnitude(source, test, raw, patterns, depth);
        };
        for (magnitude, limit) in [(left, right), (right, left)] {
            if self.number(limit) == Some(patterns.infinity)
                && source.class(magnitude).width() == Some(patterns.format.bits() - 1)
                && matches!(self.op(magnitude)?, Op::Convert { value } if value == raw)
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
        } = self.op(at)?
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
    fn varying(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        test: Predicate,
        other: Self,
        native: bool,
    ) -> ValueId {
        let patterns = self.patterns;
        let class = patterns.class();
        let left = b.convert(class, rebuild.value(self.raw));
        let right = b.convert(class, rebuild.value(other.raw));
        let (test, negate) = test.positive();
        let result = if matches!(test, Predicate::Equal) {
            patterns.same(b, left, right)
        } else {
            let (left, right) = if matches!(test, Predicate::Greater) {
                (right, left)
            } else {
                (left, right)
            };
            if native {
                patterns.native_less(b, left, right)
            } else {
                patterns.less(b, left, right)
            }
        };
        if negate { invert(b, result) } else { result }
    }

    fn constant(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        test: Predicate,
        constant: u64,
        encoding: Encoding,
    ) -> ValueId {
        let patterns = self.patterns;
        let value = b.convert(patterns.class(), rebuild.value(self.raw));
        let result = match test {
            Predicate::Less | Predicate::AtLeast => self.below(b, value, constant, encoding),
            Predicate::Equal | Predicate::Different => patterns.equal(b, value, constant),
            Predicate::Greater | Predicate::AtMost => {
                self.below(b, value, constant.saturating_add(1), encoding)
            }
        };
        match test {
            Predicate::AtLeast | Predicate::Different | Predicate::Greater => invert(b, result),
            _ => result,
        }
    }

    fn below(self, b: &mut Builder, value: ValueId, rank: u64, encoding: Encoding) -> ValueId {
        let p = self.patterns;
        // With negative numbers (including -0) excluded, both NaN
        // signs already sort above every nonnegative number as bits.
        if matches!(encoding, Encoding::NonnegativeOrNan)
            && (p.sign..=p.sign + p.infinity).contains(&rank)
        {
            let limit = b.constant(p.class(), rank - p.sign);
            return b.compare(Relation::Less, value, limit);
        }
        // Below a number other than +0 is numerically below it: the order
        // differs from the numeric one only at the two zeros, and +0 is
        // the only threshold with a number numerically equal and below it,
        // -0. Reversing the comparison excludes both signs of NaN, which
        // rank after every number.
        if matches!(encoding, Encoding::Native)
            && (p.sign - p.infinity..=p.sign + p.infinity).contains(&rank)
        {
            if rank == p.sign {
                return p.native_below_zero(b, value);
            }
            let limit = b.constant(p.class(), p.pattern(rank));
            let at_least_or_nan = b.float_not_above(p.format, limit, value);
            return invert(b, at_least_or_nan);
        }
        p.below(b, value, rank)
    }
}

impl Patterns {
    fn same(self, b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
        let same_bits = b.compare(Relation::Equal, left, right);
        b.if_(
            same_bits,
            &[Class::Word],
            |b| {
                let yes = b.constant(Class::Word, 1);
                b.yield_(&[yes]);
            },
            |b| {
                let cutoff = self.number_cutoff(b);
                let a = self.is_number(b, left, cutoff);
                let c = self.is_number(b, right, cutoff);
                let numbers = b.binary(Binary::Or, a, c);
                let both = invert(b, numbers);
                b.yield_(&[both]);
            },
        )[0]
    }

    fn less(self, b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
        let class = self.class();
        let combined = b.binary(Binary::Or, left, right);
        let cutoff = b.constant(class, self.infinity + 1);
        // Each pattern is at most their bitwise OR. Below the cutoff both
        // are nonnegative numbers, whose unsigned encodings are ordered.
        let ordered_bits = b.compare(Relation::Less, combined, cutoff);
        b.if_(
            ordered_bits,
            &[Class::Word],
            |b| {
                let result = b.compare(Relation::Less, left, right);
                b.yield_(&[result]);
            },
            |b| {
                let result = self.other_less(b, combined, left, right);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// `left` before `right`, deciding by a float comparison where the two
    /// are ordered and unequal numbers: the order agrees with the numeric
    /// one there. Where they are numerically equal (the same value or the
    /// two zeros) or either is NaN, it reads the patterns.
    fn native_less(self, b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
        let not_above = b.float_not_above(self.format, left, right);
        b.if_(
            not_above,
            &[Class::Word],
            |b| {
                let not_below = b.float_not_above(self.format, right, left);
                let result = b.if_(
                    not_below,
                    &[Class::Word],
                    |b| {
                        let result = self.unordered_or_equal_less(b, left, right);
                        b.yield_(&[result]);
                    },
                    |b| {
                        let yes = b.constant(Class::Word, 1);
                        b.yield_(&[yes]);
                    },
                )[0];
                b.yield_(&[result]);
            },
            |b| {
                let no = b.constant(Class::Word, 0);
                b.yield_(&[no]);
            },
        )[0]
    }

    /// `left` before `right` where neither is numerically below the other.
    /// Most often the two are one pattern, such as two infinities.
    fn unordered_or_equal_less(self, b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
        let same = b.compare(Relation::Equal, left, right);
        b.if_(
            same,
            &[Class::Word],
            |b| {
                let no = b.constant(Class::Word, 0);
                b.yield_(&[no]);
            },
            |b| {
                let result = self.less(b, left, right);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// Whether `value` ranks below +0: it is a negative number, -0
    /// included. A positive value is decided by one comparison.
    fn native_below_zero(self, b: &mut Builder, value: ValueId) -> ValueId {
        let class = self.class();
        let zero = b.constant(class, 0);
        let at_most_or_nan = b.float_not_above(self.format, value, zero);
        b.if_(
            at_most_or_nan,
            &[Class::Word],
            |b| {
                let zero = b.constant(class, 0);
                let at_least_or_nan = b.float_not_above(self.format, zero, value);
                let result = b.if_(
                    at_least_or_nan,
                    &[Class::Word],
                    |b| {
                        // A zero or NaN: only -0 ranks below +0.
                        let negative_zero = b.constant(class, self.sign);
                        let result = b.compare(Relation::Equal, value, negative_zero);
                        b.yield_(&[result]);
                    },
                    |b| {
                        let yes = b.constant(Class::Word, 1);
                        b.yield_(&[yes]);
                    },
                )[0];
                b.yield_(&[result]);
            },
            |b| {
                let no = b.constant(Class::Word, 0);
                b.yield_(&[no]);
            },
        )[0]
    }

    /// The pattern of the number at `rank`.
    const fn pattern(self, rank: u64) -> u64 {
        if rank < self.sign {
            self.format.greatest() - rank
        } else {
            rank - self.sign
        }
    }

    fn other_less(
        self,
        b: &mut Builder,
        combined: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let cutoff = self.number_cutoff(b);
        let a = self.is_number(b, left, cutoff);
        b.if_(
            a,
            &[Class::Word],
            |b| {
                let c = self.is_number(b, right, cutoff);
                let result = self.right_number(b, c, combined, [left, right]);
                b.yield_(&[result]);
            },
            |b| {
                let no = b.constant(Class::Word, 0);
                b.yield_(&[no]);
            },
        )[0]
    }

    fn right_number(
        self,
        b: &mut Builder,
        number: ValueId,
        combined: ValueId,
        [left, right]: [ValueId; 2],
    ) -> ValueId {
        b.if_(
            number,
            &[Class::Word],
            |b| {
                let result = self.number_less(b, combined, left, right);
                b.yield_(&[result]);
            },
            |b| {
                let yes = b.constant(Class::Word, 1);
                b.yield_(&[yes]);
            },
        )[0]
    }

    fn number_less(
        self,
        b: &mut Builder,
        combined: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let sign = b.constant(self.class(), self.sign);
        // Within the negative half the encoding runs backwards. Across the
        // sign boundary negative numbers also have the larger raw patterns.
        let nonnegative = b.compare(Relation::Less, combined, sign);
        b.if_(
            nonnegative,
            &[Class::Word],
            |b| {
                let less = b.compare(Relation::Less, left, right);
                b.yield_(&[less]);
            },
            |b| {
                let less = b.compare(Relation::Less, right, left);
                b.yield_(&[less]);
            },
        )[0]
    }

    fn is_nan(self, b: &mut Builder, value: ValueId) -> ValueId {
        let doubled = b.binary_at(Class::fixed(64), Binary::Add, value, value);
        let doubled = b.convert(self.class(), doubled);
        let infinity = b.constant(self.class(), self.infinity * 2);
        b.compare(Relation::Less, infinity, doubled)
    }

    fn number_cutoff(self, b: &mut Builder) -> ValueId {
        if self.format == Format::Binary64 {
            return b.constant(self.class(), self.infinity * 2 + 1);
        }
        let magnitude = Class::fixed(self.format.bits() - 1);
        b.constant(magnitude, self.infinity + 1)
    }

    fn is_number(self, b: &mut Builder, value: ValueId, cutoff: ValueId) -> ValueId {
        let positive_bits = if self.format == Format::Binary64 {
            // Doubling a full word discards its sign without a mask load.
            b.binary_at(self.class(), Binary::Add, value, value)
        } else {
            b.convert(Class::fixed(self.format.bits() - 1), value)
        };
        b.compare(Relation::Less, positive_bits, cutoff)
    }

    fn equal(self, b: &mut Builder, value: ValueId, rank: u64) -> ValueId {
        if rank == self.sign | self.nan() {
            return self.is_nan(b, value);
        }
        if !(self.sign - self.infinity - 1..=self.sign + self.infinity).contains(&rank) {
            return b.constant(Class::Word, 0);
        }
        let raw = b.constant(self.class(), self.pattern(rank));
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
