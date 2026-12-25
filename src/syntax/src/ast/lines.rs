//! Finds the values that can be a line of a block, such as `print!(x)`, whose
//! result nothing uses.

use super::{ExprId, ExprKind, Name, Statement, Tree};

impl Tree {
    /// Returns the effect that `expr` calls: `print!` for `print!(x)`, and
    /// `pair!` for `pair!.{a: 1, b: 2}`. Ignores calls in its arguments.
    pub(crate) fn called_effect(&self, expr: ExprId, source: &str) -> Option<Name> {
        let name = match self[expr].kind {
            ExprKind::Method { name, .. } => name,
            ExprKind::Call(function, _) | ExprKind::Build { function, .. } => {
                match self[self.bare(function)].kind {
                    ExprKind::Name(name) | ExprKind::Member(_, name) => name,
                    _ => return None,
                }
            }
            _ => return None,
        };
        name.is_effect(source).then_some(name)
    }

    /// Whether a value is `print!(x)`, `read!(x)?` or `dbg(x)`.
    #[must_use]
    pub fn is_effect_call(&self, value: ExprId, source: &str) -> bool {
        let mut called = self.bare(value);
        while let ExprKind::Try(tried) = self[called].kind {
            called = self.bare(tried);
        }
        let is_dbg = matches!(self[called].kind, ExprKind::Call(head, _)
            if matches!(self[self.bare(head)].kind, ExprKind::Name(name) if name.text(source) == "dbg"));
        is_dbg || self.called_effect(called, source).is_some()
    }

    /// Whether a value can be a line that isn't the block's result. `f(x)?`
    /// can, because it can return early.
    #[must_use]
    pub fn may_stand_alone(&self, value: ExprId, source: &str) -> bool {
        self.is_unit_valued(value, source)
            || self.is_effect_call(value, source)
            || matches!(self[self.bare(value)].kind, ExprKind::Try(_))
    }

    /// Whether a value is an `if` whose branches can be `{}`, or any `is` with
    /// arms. A later pass rejects `x is (A then 1)` on such a line.
    #[must_use]
    pub fn is_unit_valued(&self, value: ExprId, source: &str) -> bool {
        match self[self.bare(value)].kind {
            ExprKind::Match(..) => true,
            ExprKind::If { yes, no, .. } => {
                self.is_unit_branch(yes, source) && self.is_unit_branch(no, source)
            }
            _ => false,
        }
    }

    /// Whether the value of a branch can be `{}`. An effect that returns
    /// something else is rejected later, when types are known.
    pub(crate) fn is_unit_branch(&self, branch: ExprId, source: &str) -> bool {
        let branch = self.bare(branch);
        match self[branch].kind {
            ExprKind::Record(fields) => fields.is_empty(),
            ExprKind::Return(_) => true,
            ExprKind::Block(lines) => {
                let lines = &self[lines];
                if lines.iter().any(|line| line.is_early_return()) {
                    return false;
                }
                match lines.last() {
                    Some(&Statement::Value(result)) => self.is_unit_branch(result, source),
                    _ => true,
                }
            }
            _ => self.may_stand_alone(branch, source),
        }
    }
}
