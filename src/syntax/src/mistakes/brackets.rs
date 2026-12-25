use crate::ast::Span;
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::mistakes::Unexpected;
use faun_diagnostics::syntax::expressions;
use faun_diagnostics::syntax::tokens;

impl Unexpected<'_> {
    pub(super) fn misplaced_closing(&self, token: Token) -> Option<SyntaxError> {
        if token.kind == Kind::RParen
            && self.kind(-1) == Some(Kind::LParen)
            && self.expects("an expression")
        {
            return self.empty_parentheses();
        }
        if self.is_unopened() {
            let open = match token.kind {
                Kind::RBracket => "[",
                Kind::RBrace => "{",
                _ => "(",
            };
            let message = tokens::unopened(token.text(self.code.source), open);
            return Some(SyntaxError::new(token.span(), message));
        }
        (self.follows_operand() && self.is_mismatched()).then(|| self.mismatched(token))
    }

    /// `()` as a value, or as the parameters of another language's lambda.
    fn empty_parentheses(&self) -> Option<SyntaxError> {
        let message = match self.kind(1) {
            Some(Kind::Arrow | Kind::FatArrow) if self.code.begins_argument(self.at - 1) => {
                expressions::lambda_needs_parameter()
            }
            Some(Kind::Arrow | Kind::FatArrow) => return None,
            _ => expressions::empty_parentheses(),
        };
        Some(SyntaxError::new(self.span(-1, 0), message))
    }

    /// Whether the token closes another bracket than the one still open.
    fn is_mismatched(&self) -> bool {
        self.opener()
            .is_some_and(|open| partner(self.code.tokens[open]) != self.text(0))
    }

    /// The token closes a bracket outside the innermost one, `[f(a]`, or it
    /// was meant to be the innermost one's partner, `(a, b]`.
    fn mismatched(&self, token: Token) -> SyntaxError {
        let innermost = self.opener().unwrap_or(self.at);
        let open = self.code.tokens[innermost];
        let outside = Unexpected {
            at: innermost,
            ..*self
        };
        let closes_another = outside
            .opener()
            .is_some_and(|outer| partner(self.code.tokens[outer]) == self.text(0));
        if closes_another {
            return unclosed(open, self.code.source);
        }
        SyntaxError::new(
            token.span(),
            tokens::mismatched(
                open.text(self.code.source),
                token.text(self.code.source),
                partner(open),
            ),
        )
    }

    fn is_unopened(&self) -> bool {
        self.opener().is_none() && self.expects("a new line")
    }

    /// An unfinished line at the end of the file is first of all one whose
    /// bracket is still open.
    pub(super) fn end_of_file(&self, token: Token) -> SyntaxError {
        if let Some(open) = self.opener() {
            return unclosed(self.code.tokens[open], self.code.source);
        }
        let end = self.token(-1).map_or(token.start, |last| last.end);
        SyntaxError::new(
            Span { start: end, end },
            tokens::unexpected_end_of_file(self.expected),
        )
    }
}

pub(crate) fn unclosed(open: Token, source: &str) -> SyntaxError {
    SyntaxError::new(
        open.span(),
        tokens::unclosed(open.text(source), partner(open)),
    )
}

pub(super) const fn partner(open: Token) -> &'static str {
    match open.kind {
        Kind::LBracket => "]",
        Kind::LBrace => "}",
        _ => ")",
    }
}
