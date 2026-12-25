//! Finds a test that is always true or always false, such as `n >= 0` on a
//! `Nat`, `x % 4 == 4`, `x != 1 | x != 2` or `x == x`.
//!
//! Only operators are checked, and only on the standard library's types. The
//! `equals` of another type may do anything. If `equals` or `compare` is called
//! by name, comparing a value with itself was probably meant.

use num_bigint::BigInt;

use super::same_code::{has_effect, is_same};
use super::{Found, Written};
use crate::ast::Span;
use crate::blessed::LiteralExpr;
use crate::check::{Ty, View};
use crate::literal::Sign;
use crate::typed as t;
use faun_diagnostics::diagnostic::with_article;
use faun_diagnostics::warnings::{Always, Certainty, Warning};

pub(super) fn find(written: Written<'_>) -> Vec<Found> {
    let mut found = Vec::new();
    for clause in written.clauses {
        let mut tests = Tests {
            written,
            clause,
            found: &mut found,
        };
        for expression in clause.exprs() {
            tests.visit(expression, None);
        }
    }
    found
}

struct Tests<'a, 'f> {
    written: Written<'a>,
    clause: &'a t::Clause,
    found: &'f mut Vec<Found>,
}

/// An operator that joins tests: `&` or `|` on `Bool`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Joined {
    And,
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    Equal,
    NotEqual,
    Less,
    AtMost,
    Greater,
    AtLeast,
}

impl Relation {
    const fn operator(self) -> &'static str {
        match self {
            Self::Equal => "==",
            Self::NotEqual => "!=",
            Self::Less => "<",
            Self::AtMost => "<=",
            Self::Greater => ">",
            Self::AtLeast => ">=",
        }
    }

    const fn negated(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::Less => Self::AtLeast,
            Self::AtMost => Self::Greater,
            Self::Greater => Self::AtMost,
            Self::AtLeast => Self::Less,
        }
    }

    /// The relation with its operands exchanged.
    const fn flipped(self) -> Self {
        match self {
            Self::Equal | Self::NotEqual => self,
            Self::Less => Self::Greater,
            Self::AtMost => Self::AtLeast,
            Self::Greater => Self::Less,
            Self::AtLeast => Self::AtMost,
        }
    }

    const fn method(self) -> &'static str {
        match self {
            Self::Equal | Self::NotEqual => "equals",
            _ => "compare",
        }
    }

    const fn of_equal_values(self) -> Always {
        match self {
            Self::Equal | Self::AtMost | Self::AtLeast => Always::True,
            Self::NotEqual | Self::Less | Self::Greater => Always::False,
        }
    }
}

/// A comparison as written, such as `left < right`.
struct Comparison<'a> {
    left: &'a t::Expr,
    relation: Relation,
    right: &'a t::Expr,
}

/// A comparison of a value with a number, such as `value < 10`.
struct Limited<'a> {
    test: Span,
    value: &'a t::Expr,
    relation: Relation,
    limit: BigInt,
}

/// The whole numbers from `least` to `greatest`, without those in `except`.
#[derive(Clone)]
struct Range {
    least: Option<BigInt>,
    greatest: Option<BigInt>,
    except: Vec<BigInt>,
}

impl Range {
    fn keep(&mut self, relation: Relation, limit: &BigInt) {
        match relation {
            Relation::Equal => {
                self.keep_from(limit.clone());
                self.keep_to(limit.clone());
            }
            Relation::NotEqual => self.except.push(limit.clone()),
            Relation::Less => self.keep_to(limit - 1),
            Relation::AtMost => self.keep_to(limit.clone()),
            Relation::Greater => self.keep_from(limit + 1),
            Relation::AtLeast => self.keep_from(limit.clone()),
        }
    }

    fn keep_from(&mut self, least: BigInt) {
        if self.least.as_ref().is_none_or(|before| *before < least) {
            self.least = Some(least);
        }
    }

    fn keep_to(&mut self, greatest: BigInt) {
        if self
            .greatest
            .as_ref()
            .is_none_or(|before| *before > greatest)
        {
            self.greatest = Some(greatest);
        }
    }

    fn is_empty(&self) -> bool {
        let (Some(least), Some(greatest)) = (&self.least, &self.greatest) else {
            return false;
        };
        let mut left = least.clone();
        while left <= *greatest && self.except.contains(&left) {
            left += 1;
        }
        left > *greatest
    }

    fn is_empty_with(&self, relation: Relation, limit: &BigInt) -> bool {
        let mut kept = self.clone();
        kept.keep(relation, limit);
        kept.is_empty()
    }
}

impl<'a> Tests<'a, '_> {
    fn visit(&mut self, expression: &'a t::Expr, outer: Option<Joined>) {
        if let Some(comparison) = self.comparison(expression) {
            let found = self.decide(expression.span, &comparison);
            self.found.extend(found);
            self.visit(comparison.left, None);
            self.visit(comparison.right, None);
        } else if let Some((joined, [left, right])) = self.joined(expression) {
            if outer != Some(joined) {
                let found = self.decide_joined(joined, expression);
                self.found.extend(found);
            }
            self.visit(left, Some(joined));
            self.visit(right, Some(joined));
        } else {
            expression.for_each_child(|child| self.visit(child, None));
        }
    }

    fn joined(&self, expression: &'a t::Expr) -> Option<(Joined, [&'a t::Expr; 2])> {
        let t::ExprKind::Connective(t::Target::Direct(method), left, right) = &expression.kind
        else {
            return None;
        };
        let prelude = self.written.prelude;
        let joined = if *method == prelude.bool_and {
            Joined::And
        } else if *method == prelude.bool_or {
            Joined::Or
        } else {
            return None;
        };
        Some((joined, [left, right]))
    }

    fn comparison(&self, expression: &'a t::Expr) -> Option<Comparison<'a>> {
        let t::ExprKind::Method(t::Target::Direct(method), arguments) = &expression.kind else {
            return None;
        };
        let prelude = self.written.prelude;
        let ([left, right], relation) = match arguments.as_slice() {
            [left, right] => ([left, right], Relation::Equal),
            [compared] => {
                let relation = match *method {
                    name if name == prelude.bool_not => Relation::NotEqual,
                    name if name == prelude.order_lt => Relation::Less,
                    name if name == prelude.order_le => Relation::AtMost,
                    name if name == prelude.order_gt => Relation::Greater,
                    name if name == prelude.order_ge => Relation::AtLeast,
                    _ => return None,
                };
                let t::ExprKind::Method(_, operands) = &compared.kind else {
                    return None;
                };
                let [left, right] = operands.as_slice() else {
                    return None;
                };
                ([left, right], relation)
            }
            _ => return None,
        };
        (self.operator(left, right) == Some(relation.operator())).then_some(Comparison {
            left,
            relation,
            right,
        })
    }

    /// Returns the operator written between two operands.
    ///
    /// This finds no operator in a method call such as `a.equals(b)`, where the
    /// name is after the first operand, or in a pattern such as `==name`, where
    /// the operator is before both.
    fn operator(&self, left: &t::Expr, right: &t::Expr) -> Option<&'a str> {
        let between = Span {
            start: left.span.end,
            end: right.span.start,
        };
        if between.start > between.end {
            return None;
        }
        let source = self.written.source;
        between
            .text(source)
            .trim_start_matches(|character: char| character == ')' || character.is_whitespace())
            .split(|character: char| character == '(' || character.is_whitespace())
            .next()
    }

    fn text(&self, expression: &t::Expr) -> &'a str {
        expression.span.text(self.written.source)
    }

    fn decide(&self, test: Span, comparison: &Comparison<'_>) -> Option<Found> {
        let Some(limited) = self.limited(test, comparison) else {
            return self.decide_with_itself(test, comparison);
        };
        let range = self.range(limited.value)?;
        let result = decided(&range, &limited)?;
        let certainty = self.reason(&limited, &range);
        Some(Found {
            at: test,
            warning: Warning::DecidedTest {
                result,
                certainty,
                instead: self.subtraction(&limited),
            },
        })
    }

    fn decide_with_itself(&self, test: Span, comparison: &Comparison<'_>) -> Option<Found> {
        let Comparison {
            left,
            relation,
            right,
        } = *comparison;
        // `'a' == 97` and `[1] == [1]` are tests of the equality itself.
        let is_certain = reads_a_name(left)
            && self.is_standard(left.ty)
            && is_same(left, right)
            && !has_effect(left, self.clause, self.written.symbols);
        if !is_certain {
            return None;
        }
        let is_float = |ty: Ty| {
            let mut floats = self.written.prelude.floats.iter();
            matches!(ty.view(), View::Named(name, _) if floats.any(|float| float.ty == name))
        };
        let nan = match (&left.kind, relation) {
            _ if !is_float(left.ty) => None,
            (t::ExprKind::Local(_) | t::ExprKind::Project(..), Relation::Equal) => {
                Some(format!("!{}.is_nan()", self.text(left)))
            }
            (t::ExprKind::Local(_) | t::ExprKind::Project(..), Relation::NotEqual) => {
                Some(format!("{}.is_nan()", self.text(left)))
            }
            _ => None,
        };
        Some(Found {
            at: test,
            warning: Warning::ComparedWithItself {
                result: relation.of_equal_values(),
                method: relation.method(),
                nan,
            },
        })
    }

    /// Returns whether only the standard library's code decides when two values
    /// of `ty` are equal.
    fn is_standard(&self, ty: Ty) -> bool {
        let prelude = self.written.prelude;
        match ty.view() {
            View::Named(name, arguments) => {
                let plain = [
                    prelude.bool_,
                    prelude.nat,
                    prelude.int,
                    prelude.str_,
                    prelude.order,
                    prelude.list,
                    prelude.result,
                ];
                let is_number = prelude.words.iter().any(|word| word.ty == name)
                    || prelude.floats.iter().any(|float| float.ty == name);
                (is_number || plain.contains(&name))
                    && arguments.iter().all(|&argument| self.is_standard(argument))
            }
            View::Tuple(members) => members.iter().all(|&member| self.is_standard(member)),
            // Inference may leave a row open although it has no other tags.
            View::Variants(tags, rest)
                if rest.is_none_or(|rest| matches!(rest.view(), View::Var(_))) =>
            {
                let mut fields = tags.iter().flat_map(|(_, fields)| fields);
                fields.all(|&field| self.is_standard(field))
            }
            View::Record(fields, None) => fields.iter().all(|&(_, field)| self.is_standard(field)),
            _ => false,
        }
    }

    fn limited<'e>(&self, test: Span, comparison: &Comparison<'e>) -> Option<Limited<'e>> {
        let Comparison {
            left,
            relation,
            right,
        } = *comparison;
        match (self.number(left), self.number(right)) {
            (None, Some(limit)) => Some(Limited {
                test,
                value: left,
                relation,
                limit,
            }),
            (Some(limit), None) => Some(Limited {
                test,
                value: right,
                relation: relation.flipped(),
                limit,
            }),
            _ => None,
        }
    }

    /// Returns the whole number that `expression` is written as.
    fn number(&self, expression: &t::Expr) -> Option<BigInt> {
        self.range_of_type(expression.ty)?;
        match &expression.kind {
            t::ExprKind::Literal(literal) => self.literal(literal),
            t::ExprKind::Numeral(number) if number.scale.is_none() => {
                let magnitude = BigInt::from(number.magnitude.clone());
                Some(match number.sign {
                    Sign::Negative => -magnitude,
                    Sign::Nonnegative => magnitude,
                })
            }
            _ => None,
        }
    }

    fn literal(&self, literal: &LiteralExpr) -> Option<BigInt> {
        match literal {
            LiteralExpr::Natural(number)
            | LiteralExpr::Narrowed {
                written: number, ..
            } => Some(number.clone().into()),
            LiteralExpr::Call(name, arguments) if *name == self.written.prelude.int_neg => {
                let [positive] = arguments.as_slice() else {
                    return None;
                };
                self.literal(positive).map(|number| -number)
            }
            _ => None,
        }
    }

    fn range_of_type(&self, ty: Ty) -> Option<Range> {
        let View::Named(name, _) = ty.view() else {
            return None;
        };
        let prelude = self.written.prelude;
        let mut words = prelude.words.iter();
        let (least, greatest) = if name == prelude.int {
            (None, None)
        } else if name == prelude.nat {
            (Some(0.into()), None)
        } else {
            let word = words.find(|word| word.ty == name)?;
            let bits: u32 = word.name.strip_prefix('U')?.parse().ok()?;
            (Some(0.into()), Some(BigInt::from(2).pow(bits) - 1))
        };
        Some(Range {
            least,
            greatest,
            except: Vec::new(),
        })
    }

    /// Returns the numbers that `value` can be. A remainder is Euclidean, so
    /// it's never below 0.
    fn range(&self, value: &t::Expr) -> Option<Range> {
        let range = self.range_of_type(value.ty)?;
        let Some(divisor) = self.divisor(value) else {
            return Some(range);
        };
        Some(Range {
            least: Some(0.into()),
            greatest: Some(divisor - 1),
            except: Vec::new(),
        })
    }

    /// Returns the size of the divisor if `value` is a remainder by a number. A
    /// remainder by 0 is the dividend itself, so the divisor doesn't limit it.
    fn divisor(&self, value: &t::Expr) -> Option<BigInt> {
        let [dividend, divisor] = operands(value)?;
        let divisor = self.number(divisor).filter(|_| {
            let operator = self.operator(dividend, divisor);
            operator == Some("%")
        })?;
        let size = BigInt::from(divisor.magnitude().clone());
        (size > BigInt::ZERO).then_some(size)
    }

    fn reason(&self, limited: &Limited<'_>, range: &Range) -> Certainty {
        let named = || match limited.value.ty.view() {
            View::Named(name, _) => with_article(self.written.symbols.spelling(name)),
            _ => unreachable!("a number has a named type"),
        };
        let remainder = |size| format!("a remainder by {size}");
        let kind = self.divisor(limited.value).map_or_else(named, remainder);
        match (&range.least, &range.greatest) {
            (Some(least), Some(greatest)) if least == greatest => Certainty::AlwaysIs {
                kind,
                value: least.to_string(),
            },
            (_, Some(greatest)) if limited.limit >= *greatest => Certainty::NeverAbove {
                kind,
                greatest: greatest.to_string(),
            },
            (least, _) => Certainty::NeverBelow {
                kind,
                least: least.clone().unwrap_or_default().to_string(),
            },
        }
    }

    /// Suggests `a < b` for `a - b < 0`. On `Nat`, a difference that would be
    /// below 0 is 0.
    fn subtraction(&self, limited: &Limited<'_>) -> Option<String> {
        let [left, right] = operands(limited.value)?;
        let is_nat = matches!(limited.value.ty.view(),
            View::Named(name, _) if name == self.written.prelude.nat);
        let is_order = matches!(limited.relation, Relation::Less | Relation::AtLeast);
        let is_difference = is_nat && self.operator(left, right) == Some("-");
        (is_difference && is_order && limited.limit == BigInt::ZERO).then(|| {
            let operator = limited.relation.operator();
            format!("{} {operator} {}", self.text(left), self.text(right))
        })
    }

    /// Finds tests of one value that decide the whole: joined by `&`, no number
    /// passes them all, or joined by `|`, every number passes one.
    fn decide_joined(&self, joined: Joined, expression: &'a t::Expr) -> Option<Found> {
        let mut leaves = Vec::new();
        self.leaves(joined, expression, &mut leaves);
        let limited: Vec<Limited<'_>> = leaves
            .iter()
            .filter_map(|leaf| {
                let limited = self.limited(leaf.span, &self.comparison(leaf)?)?;
                let range = self.range(limited.value)?;
                decided(&range, &limited).is_none().then_some(limited)
            })
            .collect();
        for (at, last) in limited.iter().enumerate() {
            let earlier: Vec<_> = limited[..at]
                .iter()
                .filter(|earlier| is_same(earlier.value, last.value))
                .collect();
            if earlier.is_empty() || has_effect(last.value, self.clause, self.written.symbols) {
                continue;
            }
            let Some(conflict) = self.conflict(joined, &earlier, last) else {
                continue;
            };
            let (first, pair) = match conflict {
                Conflict::With(one) => (one, Some([one, last])),
                Conflict::WithAll => (earlier[0], None),
            };
            return Some(Found {
                at: first.test.through(last.test),
                warning: self.joined_warning(joined, pair, leaves.len() == 2),
            });
        }
        None
    }

    /// Returns the tests in `earlier` that decide the whole together with
    /// `last`.
    fn conflict<'l>(
        &self,
        joined: Joined,
        earlier: &[&'l Limited<'a>],
        last: &Limited<'_>,
    ) -> Option<Conflict<'l, 'a>> {
        // `a | b` is always true if `!a & !b` never is.
        let relation = |limited: &Limited<'_>| match joined {
            Joined::And => limited.relation,
            Joined::Or => limited.relation.negated(),
        };
        let mut range = self.range(last.value)?;
        range.keep(relation(last), &last.limit);
        for one in earlier {
            if range.is_empty_with(relation(one), &one.limit) {
                return Some(Conflict::With(one));
            }
        }
        for one in earlier {
            range.keep(relation(one), &one.limit);
        }
        range.is_empty().then_some(Conflict::WithAll)
    }

    /// `pair` is given if two tests alone decide the result.
    fn joined_warning(
        &self,
        joined: Joined,
        pair: Option<[&Limited<'_>; 2]>,
        is_whole: bool,
    ) -> Warning {
        let certainty = pair.map_or(Certainty::Together, |pair| {
            let [first, second] = pair.map(|one| one.test.text(self.written.source).to_owned());
            match joined {
                Joined::And => Certainty::NeverBoth { first, second },
                Joined::Or => Certainty::AlwaysOne { first, second },
            }
        });
        let result = match joined {
            Joined::And => Always::False,
            Joined::Or => Always::True,
        };
        let other = match joined {
            Joined::And => Relation::Equal,
            Joined::Or => Relation::NotEqual,
        };
        let instead = pair
            .filter(|pair| is_whole && pair.iter().all(|one| one.relation == other))
            .map(|pair| {
                let [first, second] = pair.map(|one| one.test.text(self.written.source));
                let operator = match joined {
                    Joined::And => "|",
                    Joined::Or => "&",
                };
                format!("{first} {operator} {second}")
            });
        Warning::DecidedTest {
            result,
            certainty,
            instead,
        }
    }

    fn leaves(&self, outer: Joined, expression: &'a t::Expr, leaves: &mut Vec<&'a t::Expr>) {
        match self.joined(expression) {
            Some((joined, [left, right])) if joined == outer => {
                self.leaves(outer, left, leaves);
                self.leaves(outer, right, leaves);
            }
            _ => leaves.push(expression),
        }
    }
}

fn reads_a_name(expression: &t::Expr) -> bool {
    match &expression.kind {
        t::ExprKind::Local(_) | t::ExprKind::Function(_) => true,
        _ => {
            let mut found = false;
            expression.for_each_child(|child| found |= reads_a_name(child));
            found
        }
    }
}

enum Conflict<'l, 'a> {
    With(&'l Limited<'a>),
    WithAll,
}

const fn operands(expression: &t::Expr) -> Option<[&t::Expr; 2]> {
    match &expression.kind {
        t::ExprKind::Method(_, arguments) => match arguments.as_slice() {
            [left, right] => Some([left, right]),
            _ => None,
        },
        _ => None,
    }
}

fn decided(range: &Range, limited: &Limited<'_>) -> Option<Always> {
    if range.is_empty_with(limited.relation, &limited.limit) {
        Some(Always::False)
    } else if range.is_empty_with(limited.relation.negated(), &limited.limit) {
        Some(Always::True)
    } else {
        None
    }
}
