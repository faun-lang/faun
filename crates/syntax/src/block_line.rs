//! Finds a definition written as a line of a block, where only values and
//! bindings stand.

use super::ast::{ExprId, ExprKind, Name, Run, Span, Tree};
use super::error::SyntaxError;
use super::lex::{Kind, Token};
use super::lines::Written;
use super::nearby::is_short;
use super::unexpected::unclosed;
use faun_diagnostics::syntax::{blocks, expressions};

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
        let is_definition = match next.kind {
            Kind::Arrow | Kind::Colon => true,
            Kind::KwIf => self.has_guard(next),
            _ => false,
        };
        if !is_definition {
            return None;
        }
        if self.is_outside_block() {
            return Some(unclosed(self.open, self.source));
        }
        match self.read {
            Written::Value(head) if next.kind == Kind::Colon => self.typed(head),
            Written::Value(head) => self.function(head, next),
            Written::Binding { pattern, value } if next.kind == Kind::Arrow => {
                self.lambda(pattern, value)
            }
            _ => None,
        }
    }

    /// Whether an `if` on the line's row is a clause's, `f(n) if n > 0 then …`.
    /// After an effect's call it begins a line of its own.
    fn has_guard(&self, next: Token) -> bool {
        let Written::Value(head) = self.read else {
            return false;
        };
        let ExprKind::Call(callee, _) = self.tree[head].kind else {
            return false;
        };
        !next.begins_line(self.source)
            && matches!(self.tree[callee].kind, ExprKind::Name(name) if !name.is_effect(self.source))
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

    fn function(&self, head: ExprId, next: Token) -> Option<SyntaxError> {
        let ExprKind::Call(callee, parameters) = self.tree[head].kind else {
            return None;
        };
        let ExprKind::Name(name) = self.tree[callee].kind else {
            return None;
        };
        let can_be_lambda = !name.is_effect(self.source) && !self.calls_itself(name);
        let message = match names(self.tree, parameters, self.source) {
            Some(parameters) if can_be_lambda => blocks::lambda_as_definition(
                name.text(self.source),
                &parameters,
                self.row_after(0).filter(|_| next.kind == Kind::Arrow),
            ),
            _ => blocks::definition_in_block(),
        };
        Some(SyntaxError::new(self.tree[head].span, message))
    }

    /// The code after the token at `at` of the rest, where its row ends the
    /// line and is short.
    fn row_after(&self, at: usize) -> Option<&str> {
        let row = self.rest.get(at + 1..)?;
        let length = row
            .iter()
            .take_while(|token| {
                let ends = token.kind == Kind::Eof || token.text(self.source) == ";";
                !ends && !token.begins_line(self.source)
            })
            .count();
        let last = row.get(length.checked_sub(1)?)?;
        let code = row[0].span().through(last.span()).text(self.source);
        let depth = |test: fn(Kind) -> bool| {
            row[..length]
                .iter()
                .filter(|token| test(token.kind))
                .count()
        };
        (is_short(code) && depth(Kind::is_opening) == depth(Kind::is_closing)).then_some(code)
    }

    /// A lambda cannot name the value it is bound to.
    fn calls_itself(&self, name: Name) -> bool {
        let name = name.text(self.source);
        let own = indentation(self.source, self.read.span(self.tree).start);
        self.rest
            .iter()
            .take_while(|token| {
                !token.begins_line(self.source) || indentation(self.source, token.start) > own
            })
            .any(|token| token.kind == Kind::Ident && token.text(self.source) == name)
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

    fn lambda(&self, pattern: ExprId, value: ExprId) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[pattern].kind else {
            return None;
        };
        let parameters = arrow_parameters(self.tree, value, self.source)?;
        Some(SyntaxError::new(
            self.tree[value].span,
            expressions::lambda_needs_bars(name.text(self.source), &parameters, self.row_after(0)),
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
            ExprKind::Name(name @ Name(_)) if !name.is_capitalised(source) => {
                Some(name.text(source))
            }
            _ => None,
        })
        .collect::<Option<_>>()?;
    (!names.is_empty()).then(|| names.join(", "))
}

fn indentation(source: &str, offset: u32) -> usize {
    let before = &source[..usize::try_from(offset).expect("spans fit in usize")];
    let line = before.rfind('\n').map_or(0, |newline| newline + 1);
    source[line..]
        .bytes()
        .take_while(|byte| matches!(byte, b' ' | b'\t'))
        .count()
}
