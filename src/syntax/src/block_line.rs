//! Finds a definition written as a line of a block, where only values and
//! bindings stand.

use super::ast::{ExprId, ExprKind, Span, Tree};
use super::code::{Code, index};
use super::error::SyntaxError;
use super::lex::{Kind, Token};
use super::mistakes::unclosed;
use super::patterns::Written;
use faun_diagnostics::syntax::blocks;

/// A line that the block opened by `open` cannot continue from.
pub(crate) struct BlockLine<'a> {
    pub(crate) tree: &'a Tree,
    pub(crate) source: &'a str,
    pub(crate) open: Token,
    /// What was read of the line.
    pub(crate) read: Written,
    /// The tokens after it.
    pub(crate) rest: &'a [Token],
}

impl BlockLine<'_> {
    /// The error where the line defines what only a file or a type can.
    pub(crate) fn definition(&self) -> Option<SyntaxError> {
        let next = *self.rest.first()?;
        let call = || {
            let Written::Value(head) = self.read else {
                return None;
            };
            let ExprKind::Call(callee, _) = self.tree[head].kind else {
                return None;
            };
            match self.tree[callee].kind {
                ExprKind::Name(name) => Some(name),
                _ => None,
            }
        };
        // A guard after an effect call starts a new line instead.
        match next.kind {
            Kind::Arrow | Kind::Colon => {}
            Kind::KwIf if !next.begins_line(self.source) && !call()?.is_effect(self.source) => {}
            _ => return None,
        }
        if self.is_outside_block() {
            return Some(unclosed(self.open, self.source));
        }
        let Written::Value(head) = self.read else {
            return None;
        };
        if next.kind == Kind::Colon {
            return self.typed(head);
        }
        call()?;
        Some(SyntaxError::new(
            self.tree[head].span,
            blocks::definition_in_block(),
        ))
    }

    /// Where the line is indented no more than the one that opens the block,
    /// the block was most likely meant to end before it.
    fn is_outside_block(&self) -> bool {
        let start = self.read.span(self.tree).start;
        let before = Span {
            start: self.open.start,
            end: start,
        };
        before.text(self.source).contains('\n')
            && indentation(self.source, start) <= indentation(self.source, self.open.start)
    }

    fn typed(&self, head: ExprId) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[head].kind else {
            return None;
        };
        let span = self.tree[head].span;
        if name.is_capitalised(self.source) {
            return Some(SyntaxError::new(span, blocks::type_in_block()));
        }
        let code = Code::new(self.rest, self.source, 0);
        let row = code.row_from(0);
        let Some(equals) = row.find(Kind::Eq) else {
            return Some(SyntaxError::new(span, blocks::signature_in_block()));
        };
        // Show a short value up to a semicolon or the end of this row.
        let first = equals + 1;
        let end = (first..row.end)
            .find(|&at| code.text_at(at) == ";")
            .unwrap_or(row.end);
        let count =
            |test: fn(Kind) -> bool| (first..end).filter(|&at| test(code.kind_at(at))).count();
        let value = code
            .part(first..end)
            .shown()
            .filter(|_| count(Kind::is_opening) == count(Kind::is_closing));
        let message = blocks::binding_with_type(name.text(self.source), value);
        Some(SyntaxError::new(code.part(0..equals).span()?, message))
    }
}

/// The parameters of a lambda that another language would write `x -> …` or
/// `(x, y) -> …`.
pub(crate) fn arrow_parameters(tree: &Tree, written: ExprId, source: &str) -> Option<String> {
    let ExprKind::Tuple(parameters) = tree[written].kind else {
        return match tree[tree.bare(written)].kind {
            ExprKind::Name(name) => Some(name.text(source).to_owned()),
            _ => None,
        };
    };
    // A named function may match only some arguments. A lambda needs
    // a name or `_` at every position.
    let names: Vec<&str> = tree[parameters]
        .iter()
        .map(|&parameter| match tree[parameter].kind {
            ExprKind::Wild => Some("_"),
            ExprKind::Name(name) if !name.is_capitalised(source) => Some(name.text(source)),
            _ => None,
        })
        .collect::<Option<_>>()?;
    (!names.is_empty()).then(|| names.join(", "))
}

fn indentation(source: &str, offset: u32) -> usize {
    let before = &source[..index(offset)];
    let line = before.rfind('\n').map_or(0, |newline| newline + 1);
    source[line..]
        .bytes()
        .take_while(|byte| matches!(byte, b' ' | b'\t'))
        .count()
}
