//! Explains brackets that are left open, closed twice or closed by the wrong
//! kind of bracket.

use super::{SyntaxError, Token, Unexpected};
use crate::lex::Kind::{Arrow, FatArrow, LBrace, LBracket, LParen, RBrace, RBracket, RParen};
use faun_diagnostics::syntax::{expressions, tokens};

impl Unexpected<'_> {
    pub(super) fn misplaced_closing(&self) -> Option<SyntaxError> {
        if self.kind(0) == RParen && self.kind(-1) == LParen && self.expects("an expression") {
            return self.empty_parentheses();
        }
        let Some(open) = self.opener() else {
            return self.expects("a new line").then(|| {
                let open = match self.kind(0) {
                    RBracket => "[",
                    RBrace => "{",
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
            Arrow | FatArrow if begins_argument => expressions::lambda_needs_parameter(),
            Arrow | FatArrow => return None,
            _ => expressions::empty_parentheses(),
        };
        Some(self.error_at(-1, 0, message))
    }

    fn is_closed_here(&self, open: usize) -> bool {
        partner(self.code.tokens[open]) == self.text(0)
    }

    /// Returns the error for a wrong closing bracket. In `(a, b]`, the `]` is
    /// wrong. In `[f(a]`, it closes the `[`, so the `)` of the innermost
    /// bracket, `open`, is missing.
    fn mismatched(&self, open: usize) -> SyntaxError {
        let outside = self.code.opener_before(open);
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
        self.after_previous(tokens::unexpected_end_of_file(self.expected))
    }
}

pub(crate) fn unclosed(open: Token, source: &str) -> SyntaxError {
    SyntaxError::new(
        open.span(),
        tokens::unclosed(open.text(source), partner(open)),
    )
}

const fn partner(open: Token) -> &'static str {
    match open.kind {
        LBracket => "]",
        LBrace => "}",
        _ => ")",
    }
}
