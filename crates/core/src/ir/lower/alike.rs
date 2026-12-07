//! Arms of a match that do the same, which one test or none tells apart.
//!
//! A wildcard is written out for each constructor it stands for, so naming
//! four of an enumeration's sixty-four leaves sixty arms alike.

use barb::{Arm, Body, Expr, ExprId};

use super::Lowering;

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
        let (left, right) = (
            self.barb.bindings(a.bindings),
            self.barb.bindings(b.bindings),
        );
        left.len() == right.len()
            && left.iter().zip(right).all(|(&x, &y)| self.same_expr(x, y))
            && self.same_expr(a.tail, b.tail)
    }

    fn same_expr(&self, a: ExprId, b: ExprId) -> bool {
        self.same_facts(a, b)
            && match (self.barb.expr(a), self.barb.expr(b)) {
                (Expr::Atom(x), Expr::Atom(y)) => x == y,
                (Expr::Static(x), Expr::Static(y)) => {
                    let (x, y) = (self.barb.constant(x), self.barb.constant(y));
                    x.owner() == y.owner() && x.encoded() == y.encoded()
                }
                (Expr::Con(x, xs), Expr::Con(y, ys)) => {
                    x == y && self.barb.atoms(xs) == self.barb.atoms(ys)
                }
                (Expr::Call(x, xs), Expr::Call(y, ys)) => {
                    x == y && self.barb.atoms(xs) == self.barb.atoms(ys)
                }
                (Expr::Match(x, xs), Expr::Match(y, ys)) => {
                    let (xs, ys) = (self.barb.arms(xs), self.barb.arms(ys));
                    let same =
                        |(l, r): (&Arm, &Arm)| l.ctor == r.ctor && self.same_body(l.body, r.body);
                    x == y && xs.len() == ys.len() && xs.iter().zip(ys).all(same)
                }
                _ => false,
            }
    }

    fn same_facts(&self, a: ExprId, b: ExprId) -> bool {
        let facts = self.facts;
        facts.expression_bounds(a) == facts.expression_bounds(b)
            && facts.argument_bounds(a) == facts.argument_bounds(b)
            && facts.scrutinee_bounds(a) == facts.scrutinee_bounds(b)
            && facts.affine(a) == facts.affine(b)
            && facts.float_comparison(a) == facts.float_comparison(b)
    }
}
