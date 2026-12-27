//! Tests that bind names where they hold, and what they decide: a branch, or
//! the line that returns early from a clause or a lambda.

use super::patterns::Taken;
use super::{Generator, Scope};
use crate::program::{Expr, Kind, Leave, Line, Ty};

impl Generator {
    /// A test, and `scope` with the names it binds where it holds.
    pub(super) fn test(&mut self, scope: &Scope, depth: usize) -> (Expr, Scope) {
        let operand = scope.operand();
        if self.rng.chance(65) {
            return (self.expr(&Ty::Bool, &operand, depth), scope.clone());
        }
        let value = self.matched_value(&operand, depth);
        let taken = Taken {
            typed: Self::is_typed(&value, scope),
            tys: vec![value.ty.clone()],
        };
        let pattern = self.tested_pattern(&taken, scope);
        let patterns = std::slice::from_ref(&pattern);
        let passed = self.binding(patterns, &taken, scope);
        let test = Expr::new(Ty::Bool, Kind::Is(Box::new(value), pattern));
        if self.rng.chance(60) {
            return (test, passed);
        }
        let also = self.expr(&Ty::Bool, &passed.guard(), depth.min(2));
        let both = Expr::apply(Ty::Bool, "({0} & {1})", vec![test, also]);
        (both, passed)
    }

    /// A line that returns early, and `scope` for the lines below it.
    pub(super) fn leave(&mut self, scope: &Scope, depth: usize) -> (Leave, Scope) {
        let ty = scope.returns.clone().expect("a body that may return early");
        let value = self.expr(&ty, &scope.operand(), depth.min(2));
        if self.rng.chance(40) {
            let test = self.expr(&Ty::Bool, &scope.operand(), depth);
            let on = true;
            return (Leave { test, on, value }, scope.clone());
        }
        let (test, passed) = self.test(scope, depth);
        let on = false;
        (Leave { test, on, value }, passed)
    }

    /// The body of a recursion's clause, which returns a `ty`: as often as
    /// not after a line or two that may return without recursing.
    pub(super) fn leaving(
        &mut self,
        ty: &Ty,
        scope: &Scope,
        body: impl FnOnce(&mut Self, &Scope) -> Expr,
    ) -> Expr {
        let mut lines = Vec::new();
        let mut scope = scope.clone();
        while lines.len() < 2 && self.rng.chance(35) {
            let returning = Scope {
                returns: Some(ty.clone()),
                ..scope.clone()
            };
            let (mut leave, passed) = self.leave(&returning, 2);
            if *ty == Ty::Nat {
                leave.value = self.bounded(leave.value);
            }
            lines.push(Line::Leave(leave));
            scope = Scope {
                returns: None,
                ..passed
            };
        }
        let body = body(self, &scope);
        if lines.is_empty() {
            return body;
        }
        Expr::new(ty.clone(), Kind::Block(lines, Box::new(body)))
    }

    /// What the `Ok` of a value contains, or else a return of its `Error`.
    pub(super) fn tried(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let value = self.expr(&Ty::result(ty.clone()), scope, depth - 1);
        Expr::apply(ty.clone(), "{0}?", vec![value.typed(&self.types)])
    }
}
