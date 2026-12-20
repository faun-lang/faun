//! The lesser of two numbers, written a second way.
//!
//! Taking `k` elements of a list answers `if n < k then n else k` of its
//! length `n`, and dropping `k` starts `n - (n monus k)` past the start:
//! the same number. Where both are written, the difference is the branch's
//! answer, so the two ends of the parts are seen to meet once shared.

use rustc_hash::FxHashMap as HashMap;

use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, Simplify, ValueId, Wrote};

/// Each difference `n - (n monus k)` of `source` that a branch before it
/// answers, by the difference: the branch answers the lesser of `n` and
/// `k`, earlier in the difference's region or in one around it, so it has
/// always run where the difference is.
pub(super) fn lesser_differences(source: &Program, wrote: &Wrote<'_>) -> HashMap<ValueId, ValueId> {
    let mut walk = Walk {
        source,
        wrote,
        lesser: Vec::new(),
        found: HashMap::default(),
    };
    for body in source.bodies() {
        walk.region(body);
    }
    walk.found
}

struct Walk<'a, 'b> {
    source: &'a Program,
    wrote: &'a Wrote<'b>,
    /// The branches before the op being read that answer the lesser of two
    /// numbers, each by the two in both orders.
    lesser: Vec<([ValueId; 2], ValueId)>,
    found: HashMap<ValueId, ValueId>,
}

impl Walk<'_, '_> {
    fn region(&mut self, region: RegionId) {
        let before = self.lesser.len();
        for (&op, results) in self.source.walk(region) {
            match op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(then_region);
                    self.region(else_region);
                    if let &[result] = results
                        && let Some([n, k]) = self.lesser_of(result)
                    {
                        self.lesser.extend([([n, k], result), ([k, n], result)]);
                    }
                }
                Op::Loop { body, .. } => self.region(body),
                Op::Binary {
                    op: Binary::Sub,
                    left,
                    right,
                } => {
                    if let Some(Op::Binary {
                        op: Binary::Monus,
                        left: n,
                        right: k,
                    }) = self.wrote.op(right)
                        && n == left
                        && let Some(&(_, lesser)) =
                            self.lesser.iter().rev().find(|(pair, _)| *pair == [n, k])
                    {
                        self.found.insert(results[0], lesser);
                    }
                }
                _ => {}
            }
        }
        self.lesser.truncate(before);
    }

    /// The two numbers `result` is the lesser of, where it answers
    /// `if a < b then a else b`.
    fn lesser_of(&self, result: ValueId) -> Option<[ValueId; 2]> {
        let choice = self.wrote.scalar_choice(self.source, result)?;
        let Op::Compare {
            relation: Relation::Less,
            left,
            right,
        } = self.wrote.op(choice.test)?
        else {
            return None;
        };
        ((left, right) == (choice.yes, choice.no)).then_some([left, right])
    }
}

impl Simplify<'_> {
    /// `n - (n monus k)` as the lesser of `n` and `k` answered before it.
    pub(super) fn lesser_difference(
        &self,
        rebuild: &super::rewrite::Rebuild<'_>,
        b: &Builder,
        result: ValueId,
    ) -> bool {
        let Some(&lesser) = self.lesser.get(&result) else {
            return false;
        };
        let class = rebuild.source().class(result);
        let lesser = rebuild.value(lesser);
        if !matches!(class, Class::Word | Class::Bounded(_))
            || !b.class(lesser).fits(class, self.word)
        {
            return false;
        }
        rebuild.stands_for(result, lesser);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::evaluate::{Config, Outcome, RejectHost, evaluate};
    use crate::ir::{Optimization, validate};
    use num_bigint::BigUint;

    const WORD: Class = Class::Word;

    /// A program of `n`, `k` and `at` answering `build`, simplified, shared
    /// and simplified again, as machine IR is before a target reads it.
    fn simplified(build: impl FnOnce(&mut Builder, [ValueId; 3]) -> ValueId) -> Program {
        let params = [("n", WORD), ("k", WORD), ("at", WORD)];
        let (mut p, main) = Program::new_with_params("main", &params);
        p.define(main, |b, args| {
            let answer = build(b, [args[0], args[1], args[2]]);
            b.ret(&[answer]);
        });
        let once = super::super::simplify(&p, Optimization::Unspecified);
        let shared = crate::ir::common::common(once);
        let twice = super::super::simplify(&shared, Optimization::Unspecified);
        validate(&twice).expect("a sound program");
        twice
    }

    fn answer(p: &Program, args: [u64; 3]) -> u64 {
        let config = Config {
            word_bits: 64,
            ..Config::default()
        };
        let args = args.map(BigUint::from);
        let evaluation = evaluate(p, p.entry(), &args, config, &mut RejectHost);
        let Outcome::Returned(values) = evaluation.expect("it runs").outcome else {
            panic!("it returns");
        };
        u64::try_from(&values[0]).expect("a word")
    }

    fn count(p: &Program, expected: impl Fn(&Op) -> bool) -> usize {
        let body = p.function(p.entry()).body().expect("a body");
        p.walk_within(body).filter(|(op, _)| expected(op)).count()
    }

    fn lesser(b: &mut Builder, n: ValueId, k: ValueId) -> ValueId {
        let below = b.compare(Relation::Less, n, k);
        b.if_(below, &[WORD], |b| b.yield_(&[n]), |b| b.yield_(&[k]))[0]
    }

    fn left_by_dropping(b: &mut Builder, n: ValueId, k: ValueId) -> ValueId {
        let rest = b.binary_at(WORD, Binary::Monus, n, k);
        b.binary_at(WORD, Binary::Sub, n, rest)
    }

    const CASES: [[u64; 3]; 5] = [[0, 0, 0], [3, 5, 7], [5, 3, 7], [4, 4, 1], [u64::MAX, 1, 2]];

    /// Taking `k` of `n` elements from `at` ends where dropping them starts.
    #[test]
    fn where_a_take_ends_and_a_drop_starts_is_one_place() {
        let p = simplified(|b, [n, k, at]| {
            let taken = lesser(b, n, k);
            let dropped = left_by_dropping(b, n, k);
            let end = b.binary_at(WORD, Binary::Add, at, taken);
            let start = b.binary_at(WORD, Binary::Add, at, dropped);
            b.compare(Relation::Equal, end, start)
        });
        assert_eq!(count(&p, |op| matches!(op, Op::Compare { .. })), 1);
        assert_eq!(
            count(&p, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Sub,
                    ..
                }
            )),
            0
        );
        for args in CASES {
            assert_eq!(answer(&p, args), 1, "{args:?}");
        }
    }

    /// The lesser of `n` and `k` worked out in one arm has not been where
    /// the other arm drops `k`.
    #[test]
    fn a_lesser_number_in_another_arm_is_not_shared() {
        let p = simplified(|b, [n, k, at]| {
            let some = b.compare(Relation::Less, at, n);
            b.if_(
                some,
                &[WORD],
                |b| {
                    let taken = lesser(b, n, k);
                    b.yield_(&[taken]);
                },
                |b| {
                    let dropped = left_by_dropping(b, n, k);
                    b.yield_(&[dropped]);
                },
            )[0]
        });
        assert_eq!(
            count(&p, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Sub,
                    ..
                }
            )),
            1
        );
        for args @ [n, k, _] in CASES {
            assert_eq!(answer(&p, args), n.min(k), "{args:?}");
        }
    }

    /// `(at + 1) + (k - 1)` is `at + (n - (n - k))`, whatever wraps.
    #[test]
    fn sums_of_the_same_terms_are_equal() {
        let p = simplified(|b, [n, k, at]| {
            let one = b.constant(WORD, 1);
            let next = b.binary_at(WORD, Binary::Add, at, one);
            let before = b.binary_at(WORD, Binary::Sub, k, one);
            let end = b.binary_at(WORD, Binary::Add, next, before);
            let apart = b.binary_at(WORD, Binary::Sub, n, k);
            let back = b.binary_at(WORD, Binary::Sub, n, apart);
            let start = b.binary_at(WORD, Binary::Add, at, back);
            b.compare(Relation::Equal, end, start)
        });
        assert_eq!(count(&p, |op| matches!(op, Op::Compare { .. })), 0);
        for args in CASES {
            assert_eq!(answer(&p, args), 1, "{args:?}");
        }
    }

    /// `at + n` and `at + k` are equal only where `n` is `k`.
    #[test]
    fn sums_of_different_terms_are_compared() {
        let p = simplified(|b, [n, k, at]| {
            let one = b.binary_at(WORD, Binary::Add, at, n);
            let other = b.binary_at(WORD, Binary::Add, at, k);
            b.compare(Relation::Equal, one, other)
        });
        assert_eq!(count(&p, |op| matches!(op, Op::Compare { .. })), 1);
        for args @ [n, k, _] in CASES {
            assert_eq!(answer(&p, args), u64::from(n == k), "{args:?}");
        }
    }
}
