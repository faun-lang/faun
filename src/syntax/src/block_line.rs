//! Finds a definition written as a line of a block, where only values and
//! bindings stand.

use super::ast::{ExprId, ExprKind, Name, Run, Span, Tree};
use super::code::{index, short};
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
        // A guard after an effect call starts a new line instead.
        match next.kind {
            Kind::Arrow | Kind::Colon => {}
            Kind::KwIf
                if !next.begins_line(self.source) && !self.callee()?.is_effect(self.source) => {}
            _ => return None,
        }
        if self.is_outside_block() {
            return Some(unclosed(self.open, self.source));
        }
        if let Written::Value(head) = self.read
            && next.kind == Kind::Colon
        {
            return self.typed(head);
        }
        self.callee()?;
        Some(SyntaxError::new(
            self.read.span(self.tree),
            blocks::definition_in_block(),
        ))
    }

    fn callee(&self) -> Option<Name> {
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

    /// The text after `=`, up to a semicolon or the end of this row.
    fn row_after(&self, equals: usize) -> Option<&str> {
        let rest = &self.rest[equals + 1..];
        let end = rest.iter().position(|token| {
            token.kind == Kind::Eof
                || token.begins_line(self.source)
                || token.text(self.source) == ";"
        })?;
        let row = &rest[..end];
        let span = row.first()?.span().through(row.last()?.span());
        let count = |test: fn(Kind) -> bool| row.iter().filter(|t| test(t.kind)).count();
        if count(Kind::is_opening) != count(Kind::is_closing) {
            return None;
        }
        short(span, self.source)
    }

    fn typed(&self, head: ExprId) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[head].kind else {
            return None;
        };
        let span = self.tree[head].span;
        if name.is_capitalised(self.source) {
            return Some(SyntaxError::new(span, blocks::type_in_block()));
        }
        let value = self.rest[1..]
            .iter()
            .take_while(|token| token.kind != Kind::Eof && !token.begins_line(self.source))
            .position(|token| token.kind == Kind::Eq);
        let Some(length) = value else {
            return Some(SyntaxError::new(span, blocks::signature_in_block()));
        };
        let typed = self.rest[0].span().through(self.rest[length].span());
        Some(SyntaxError::new(
            typed,
            blocks::binding_with_type(name.text(self.source), self.row_after(length + 1)),
        ))
    }
}

/// The parameters of a lambda that another language would write `x -> …` or
/// `(x, y) -> …`.
pub(crate) fn arrow_parameters(tree: &Tree, written: ExprId, source: &str) -> Option<String> {
    match tree[written].kind {
        ExprKind::Tuple(members) => names(tree, members, source),
        _ => match tree[tree.bare(written)].kind {
            ExprKind::Name(name) => Some(name.text(source).to_owned()),
            _ => None,
        },
    }
}

/// The parameters as written, where each is a name or `_`: a function's other
/// patterns may match only some arguments, which no lambda can.
fn names(tree: &Tree, parameters: Run<ExprId>, source: &str) -> Option<String> {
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
