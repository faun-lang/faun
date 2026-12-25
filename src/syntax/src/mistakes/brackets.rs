//! Explains brackets that are left open, closed twice or closed by the wrong
//! kind of bracket.

use super::Unexpected;
use crate::ast::Span;
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use faun_diagnostics::syntax::{expressions, tokens};

impl Unexpected<'_> {
    pub(super) fn misplaced_closing(&self) -> Option<SyntaxError> {
        if self.kind(0) == Kind::RParen
            && self.kind(-1) == Kind::LParen
            && self.expects("an expression")
        {
            return self.empty_parentheses();
        }
        let Some(open) = self.opener() else {
            return self.expects("a new line").then(|| {
                let open = match self.kind(0) {
                    Kind::RBracket => "[",
                    Kind::RBrace => "{",
                    _ => "(",
                };
                self.here(tokens::unopened(self.text(0), open))
            });
        };
        (self.follows_operand() && !self.is_closed_here(open)).then(|| self.mismatched(open))
    }

    /// Explains `()` as a value, and `f(() => 1)`.
    fn empty_parentheses(&self) -> Option<SyntaxError> {
        let begins_argument = self.code.begins_argument(self.at - 1);
        let message = match self.kind(1) {
            Kind::Arrow | Kind::FatArrow if begins_argument => {
                expressions::lambda_needs_parameter()
            }
            Kind::Arrow | Kind::FatArrow => return None,
            _ => expressions::empty_parentheses(),
        };
        Some(SyntaxError::new(self.span(-1, 0), message))
    }

    /// Whether the token is the right bracket to close the one at `open`.
    fn is_closed_here(&self, open: usize) -> bool {
        partner(self.code.tokens[open]) == self.text(0)
    }

    /// `open` is the innermost open bracket. In `[f(a]`, the `]` closes the
    /// one outside it, so its `)` is missing. In `(a, b]`, the `]` is wrong.
    fn mismatched(&self, open: usize) -> SyntaxError {
        let outside = Unexpected { at: open, ..*self }.opener();
        let bracket = self.code.tokens[open];
        if outside.is_some_and(|outside| self.is_closed_here(outside)) {
            return unclosed(bracket, self.code.source);
        }
        let written = bracket.text(self.code.source);
        self.here(tokens::mismatched(written, self.text(0), partner(bracket)))
    }

    pub(super) fn end_of_file(&self) -> SyntaxError {
        if let Some(open) = self.opener() {
            return unclosed(self.code.tokens[open], self.code.source);
        }
        let last = self.at.saturating_sub(1);
        let end = self.code.tokens[last].end;
        SyntaxError::new(
            Span { start: end, end },
            tokens::unexpected_end_of_file(self.expected),
        )
    }
}

/// Returns the error for a bracket that is never closed.
pub(crate) fn unclosed(open: Token, source: &str) -> SyntaxError {
    SyntaxError::new(
        open.span(),
        tokens::unclosed(open.text(source), partner(open)),
    )
}

const fn partner(open: Token) -> &'static str {
    match open.kind {
        Kind::LBracket => "]",
        Kind::LBrace => "}",
        _ => ")",
    }
}
