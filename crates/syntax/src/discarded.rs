//! Finds what was meant by a line whose value nothing reads.

use super::ast::{BinaryOp, Expr, ExprId, ExprKind, Name, Run, Tree};
use super::error::{LateCheck, SyntaxError};
use super::foreign::PRINTERS;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::fixes::{self, Fix};

pub(crate) fn discarded(tree: &Tree, value: ExprId, source: &str) -> SyntaxError {
    let line = Discarded { tree, source };
    let meant = tree.bare(value);
    let message = match (line.meant(meant), line.method_of_a_name(meant)) {
        (Some(fix), _) => blocks::discarded_value(fix),
        (None, Some((name, method))) => blocks::discarded_method(name, method),
        (None, None) => blocks::discarded_value(fixes::remove_or_bind()),
    };
    SyntaxError::late(LateCheck::DiscardedValue, tree[value].span, message)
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
            ExprKind::Call(called, arguments) => self.call(called, arguments),
            ExprKind::Method {
                receiver,
                name,
                arguments,
            } => self.effect_method(receiver, name, arguments),
            _ => None,
        }
    }

    /// The name and the method of `name.method(…)`.
    fn method_of_a_name(&self, value: ExprId) -> Option<(&'a str, &'a str)> {
        let ExprKind::Method { receiver, name, .. } = self.tree[value].kind else {
            return None;
        };
        Some((self.name(receiver)?, name.text(self.source)))
    }

    fn call(&self, called: ExprId, arguments: Run<ExprId>) -> Option<Fix> {
        let function = self.name(called)?;
        if self.passes_host(arguments) {
            return Some(fixes::call_as_effect(function));
        }
        PRINTERS.contains(&function).then(fixes::print_a_line)
    }

    /// A method of the host, or one passed the host, is most likely an effect
    /// whose `!` is missing.
    fn effect_method(&self, receiver: ExprId, name: Name, arguments: Run<ExprId>) -> Option<Fix> {
        if self.name(receiver) != Some("host") && !self.passes_host(arguments) {
            return None;
        }
        let receiver = self.tree[receiver].span.text(self.source);
        let method = name.text(self.source);
        Some(fixes::call_as_effect(&format!("{receiver}.{method}")))
    }

    fn passes_host(&self, arguments: Run<ExprId>) -> bool {
        self.tree[arguments]
            .iter()
            .any(|&argument| self.name(argument) == Some("host"))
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
