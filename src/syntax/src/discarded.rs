//! Finds what was meant by a line whose value nothing reads.

use super::ast::{BinaryOp, Expr, ExprId, ExprKind, Tree};
use super::error::{LateCheck, SyntaxError};
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::fixes::{self, Fix};

pub(crate) struct Discard {
    pub(crate) error: SyntaxError,
    /// Whether the line is wrong whatever its names and types are, as
    /// `name == value` and an effect that is not called are.
    pub(crate) is_certain: bool,
}

pub(crate) fn discarded(tree: &Tree, value: ExprId, source: &str) -> Discard {
    let line = Discarded { tree, source };
    let meant = tree.bare(value);
    let message = match (line.meant(meant), line.receiver_name(meant)) {
        (Some(fix), _) => blocks::discarded_value(fix),
        (None, Some(name)) => blocks::discarded_method(name, tree[meant].span.text(source)),
        (None, None) => blocks::discarded_value(fixes::remove_or_bind()),
    };
    Discard {
        error: SyntaxError::late(LateCheck::DiscardedValue, tree[value].span, message),
        is_certain: line.is_certain(meant),
    }
}

struct Discarded<'a> {
    tree: &'a Tree,
    source: &'a str,
}

impl<'a> Discarded<'a> {
    /// What to write in place of a line that is most likely another mistake.
    fn meant(&self, value: ExprId) -> Option<Fix> {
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
            ExprKind::Method { name, .. }
                if name.text(self.source) == "map" && span.text(self.source).contains("!(") =>
            {
                Some(fixes::run_on_each())
            }
            _ => None,
        }
    }

    fn is_certain(&self, value: ExprId) -> bool {
        match self.tree[value].kind {
            ExprKind::Binary {
                op: BinaryOp::Equal,
                left,
                ..
            } => matches!(self.tree[left].kind, ExprKind::Name(_)),
            ExprKind::Name(name) | ExprKind::Member(_, name) => name.is_effect(self.source),
            _ => false,
        }
    }

    /// `name` in `name.method(…)`.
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
