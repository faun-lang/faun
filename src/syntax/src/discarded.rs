//! Explains a line such as `x == 1`, whose value isn't used.

use super::ast::{BinaryOp, Expr, ExprId, ExprKind, Tree};
use super::error::{LateCheck, SyntaxError};
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::fixes::{self, Fix};

pub(crate) struct Discard {
    pub(crate) error: SyntaxError,
    /// Whether the line is wrong whatever its names mean, as `x == 1` is. A
    /// line `f(x)` might only have the wrong name.
    pub(crate) is_certain: bool,
}

pub(crate) fn discarded(tree: &Tree, value: ExprId, source: &str) -> Discard {
    let line = Discarded { tree, source };
    let meant = tree.bare(value);
    let certain = line.certain_fix(meant);
    let is_certain = certain.is_some();
    let fix = certain.or_else(|| line.likely_fix(meant));
    let message = match (fix, line.receiver_name(meant)) {
        (Some(fix), _) => blocks::discarded_value(fix),
        (None, Some(name)) => blocks::discarded_method(name, tree[meant].span.text(source)),
        (None, None) => blocks::discarded_value(fixes::remove_or_bind()),
    };
    Discard {
        error: SyntaxError::late(LateCheck::DiscardedValue, tree[value].span, message),
        is_certain,
    }
}

struct Discarded<'a> {
    tree: &'a Tree,
    source: &'a str,
}

impl<'a> Discarded<'a> {
    /// Returns `x = 1` for `x == 1`, and `f!()` for `f!`.
    fn certain_fix(&self, value: ExprId) -> Option<Fix> {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Binary {
                op: BinaryOp::Equal,
                left,
                ..
            } if matches!(self.tree[left].kind, ExprKind::Name(_)) => Some(
                fixes::bind_with_one_equals(self.tree[left].span.text(self.source)),
            ),
            ExprKind::Name(name) | ExprKind::Member(_, name) if name.is_effect(self.source) => {
                Some(fixes::call_effect(span.text(self.source)))
            }
            _ => None,
        }
    }

    /// Returns `xs.each!(…)` for `xs.map(|x| print!(x))`.
    fn likely_fix(&self, value: ExprId) -> Option<Fix> {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Method { name, .. }
                if name.text(self.source) == "map" && span.text(self.source).contains("!(") =>
            {
                Some(fixes::run_on_each())
            }
            _ => None,
        }
    }

    /// Returns the `xs` of `xs.append(1)`.
    fn receiver_name(&self, value: ExprId) -> Option<&'a str> {
        match self.tree[value].kind {
            ExprKind::Method { receiver, .. } => self.name(receiver),
            _ => None,
        }
    }

    fn name(&self, value: ExprId) -> Option<&'a str> {
        match self.tree[value].kind {
            ExprKind::Name(name) if !name.is_capitalised(self.source) => {
                Some(name.text(self.source))
            }
            _ => None,
        }
    }
}
