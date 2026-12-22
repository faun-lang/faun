//! Words the error for a line whose value nothing reads.

use super::ast::{BinaryOp, Expr, ExprId, ExprKind, Name, Run, Tree};
use super::error::{Advised, LateCheck, SyntaxError};

pub(crate) fn discarded(tree: &Tree, value: ExprId, source: &str) -> SyntaxError {
    let error = SyntaxError::late(
        LateCheck::DiscardedValue,
        tree[value].span,
        "this expression's result is discarded",
    )
    .label("unused");
    let line = Discarded { tree, source };
    let meant = tree.bare(value);
    if let Some(help) = line.meant(meant) {
        return error.help(help);
    }
    if let Some((bound, method)) = line.method_of_a_name(meant) {
        return error
            .note(format!(
                "the call returns a new value, and `{bound}` stays as it was"
            ))
            .help(format!("bind the result: `{bound} = {bound}.{method}(…)`"));
    }
    error.help("remove the line, or bind the value to a name")
}

/// What other languages call to write a line.
const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

struct Discarded<'a> {
    tree: &'a Tree,
    source: &'a str,
}

impl<'a> Discarded<'a> {
    /// What to write in place of a line that is most likely another mistake.
    fn meant(&self, value: ExprId) -> Option<String> {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Binary {
                op: BinaryOp::Equal,
                left,
                ..
            } if matches!(self.tree[left].kind, ExprKind::Name(_)) => Some(format!(
                "bind the name with one `=`: `{} = …`",
                self.tree[left].span.text(self.source)
            )),
            ExprKind::Name(name) | ExprKind::Member(_, name) if name.is_effect(self.source) => {
                Some(format!("call the effect: `{}(…)`", span.text(self.source)))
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

    fn call(&self, called: ExprId, arguments: Run<ExprId>) -> Option<String> {
        let function = self.name(called)?;
        if self.passes_host(arguments) {
            return Some(format!("call an effect with its `!`: `{function}!(…)`"));
        }
        PRINTERS
            .contains(&function)
            .then(|| "print a line with the host: `host.println!(…)`".to_owned())
    }

    /// A method of the host, or one passed the host, is most likely an effect
    /// whose `!` is missing.
    fn effect_method(
        &self,
        receiver: ExprId,
        name: Name,
        arguments: Run<ExprId>,
    ) -> Option<String> {
        if self.name(receiver) != Some("host") && !self.passes_host(arguments) {
            return None;
        }
        Some(format!(
            "call an effect with its `!`: `{}.{}!(…)`",
            self.tree[receiver].span.text(self.source),
            name.text(self.source)
        ))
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
