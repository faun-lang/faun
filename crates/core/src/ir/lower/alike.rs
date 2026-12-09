//! Arms of a match that do the same, which one test or none tells apart.
//!
//! A wildcard is written out for each constructor it stands for, so naming
//! four of an enumeration's sixty-four leaves sixty arms alike.

use barb::{Arm, Atom, Body, Expr, ExprId};

use super::Lowering;
use super::ranges::Leaf;

#[derive(Clone, Copy)]
struct Levels {
    outside: usize,
    left: usize,
    right: usize,
}

impl Levels {
    fn same(self, a: Atom, b: Atom) -> bool {
        let (a, b) = (a.0.index(), b.0.index());
        if a < self.outside {
            return a == b;
        }
        a.checked_sub(self.left)
            .is_some_and(|a| Some(a) == b.checked_sub(self.right))
    }
}

impl Lowering<'_> {
    /// `arms` with the largest set of those alike kept as one, last, where
    /// nothing is left to ask. A match whose arms are all alike is gone
    /// before lowering.
    pub(super) fn with_default(&self, arms: Vec<Arm>) -> Vec<Arm> {
        let mut alike: Vec<(Arm, usize)> = Vec::new();
        for &arm in &arms {
            match alike
                .iter_mut()
                .find(|(first, _)| self.same_body(first.body, arm.body))
            {
                Some((_, count)) => *count += 1,
                None => alike.push((arm, 1)),
            }
        }
        let Some(&(default, count)) = alike.iter().max_by_key(|&&(_, count)| count) else {
            return arms;
        };
        if count == 1 || count == arms.len() {
            return arms;
        }
        let mut kept: Vec<_> = arms
            .into_iter()
            .filter(|arm| !self.same_body(default.body, arm.body))
            .collect();
        kept.push(default);
        kept
    }

    /// Whether two bodies say the same, term for term, with the same known
    /// of each: an arm knows which constructor it is of, so what is known of
    /// one may not hold of another.
    fn same_body(&self, a: Body, b: Body) -> bool {
        self.same_body_at(
            a,
            b,
            Levels {
                outside: 0,
                left: 0,
                right: 0,
            },
        )
    }

    pub(super) fn same_range_arm(&self, a: Leaf, b: Leaf, outside: usize) -> bool {
        self.same_body_at(
            a.body,
            b.body,
            Levels {
                outside,
                left: a.level,
                right: b.level,
            },
        )
    }

    fn same_body_at(&self, a: Body, b: Body, levels: Levels) -> bool {
        let (left, right) = (
            self.barb.bindings(a.bindings),
            self.barb.bindings(b.bindings),
        );
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(&x, &y)| self.same_expr(x, y, levels))
            && self.same_expr(a.tail, b.tail, levels)
    }

    fn same_expr(&self, a: ExprId, b: ExprId, levels: Levels) -> bool {
        let same_atoms = |xs, ys| {
            let (xs, ys) = (self.barb.atoms(xs), self.barb.atoms(ys));
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| levels.same(x, y))
        };
        self.same_facts(a, b, levels)
            && match (self.barb.expr(a), self.barb.expr(b)) {
                (Expr::Atom(x), Expr::Atom(y)) => levels.same(x, y),
                (Expr::Static(x), Expr::Static(y)) => {
                    let (x, y) = (self.barb.constant(x), self.barb.constant(y));
                    x.owner() == y.owner() && x.encoded() == y.encoded()
                }
                (Expr::Con(x, xs), Expr::Con(y, ys)) => x == y && same_atoms(xs, ys),
                (Expr::Call(x, xs), Expr::Call(y, ys)) => x == y && same_atoms(xs, ys),
                (Expr::Match(x, xs), Expr::Match(y, ys)) => {
                    let (xs, ys) = (self.barb.arms(xs), self.barb.arms(ys));
                    let same = |(l, r): (&Arm, &Arm)| {
                        l.ctor == r.ctor && self.same_body_at(l.body, r.body, levels)
                    };
                    levels.same(x, y) && xs.len() == ys.len() && xs.iter().zip(ys).all(same)
                }
                _ => false,
            }
    }

    fn same_facts(&self, a: ExprId, b: ExprId, levels: Levels) -> bool {
        let facts = self.facts;
        facts.expression_bounds(a) == facts.expression_bounds(b)
            && facts.argument_bounds(a) == facts.argument_bounds(b)
            && facts.scrutinee_bounds(a) == facts.scrutinee_bounds(b)
            && same_affine(facts.affine(a), facts.affine(b), levels)
            && facts.float_comparison(a) == facts.float_comparison(b)
    }
}

fn same_affine(a: Option<&barb::Affine>, b: Option<&barb::Affine>, levels: Levels) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            a.constant == b.constant
                && a.terms.len() == b.terms.len()
                && a.terms
                    .iter()
                    .zip(&b.terms)
                    .all(|(a, b)| a.coefficient == b.coefficient && levels.same(a.atom, b.atom))
        }
        _ => false,
    }
}
