//! Words the error for a token the parser cannot continue with.

use super::error::{Advised, SyntaxError};
use super::grammar::is_name;
use super::lex::{Kind, Token};

pub(crate) struct Unexpected<'a> {
    pub(crate) tokens: &'a [Token],
    /// The index of the token the parser cannot continue with.
    pub(crate) at: usize,
    pub(crate) source: &'a str,
    pub(crate) expected: &'a [&'static str],
}

impl Unexpected<'_> {
    pub(crate) fn error(self) -> SyntaxError {
        let token = self.tokens[self.at];
        let text = token.text(self.source);
        if token.kind == Kind::Apart && text == "==" && self.is_first_on_line(token) {
            return SyntaxError::new(
                token.span(),
                "`==name` compares a part of a pattern, so no line begins with one",
            )
            .help("compare the whole value with a guard: `n if n == limit then …`");
        }
        if let Some(misplaced) = self.misplaced_section(token) {
            return misplaced;
        }
        let message = match token.kind {
            Kind::Error if token.start == token.end => "unterminated string literal".to_owned(),
            Kind::Error => format!("invalid token `{text}`"),
            Kind::MissingExponentDigits => {
                return SyntaxError::new(token.span(), "a decimal exponent needs digits")
                    .help("write digits after the exponent marker and any sign, as in `1.0e+2`");
            }
            Kind::Detached if matches!(text, "." | "..") => {
                format!("`{text}` goes against what it joins: no space around it")
            }
            Kind::Detached => format!("`{text}` goes against what it follows: no space before it"),
            Kind::Apart => apart(text).to_owned(),
            kind => self.unexpected(kind, text),
        };
        SyntaxError::new(token.span(), message)
    }

    /// `x .y` has an operand before the dot, so it is a spaced member access,
    /// which gets a different error.
    fn misplaced_section(&self, token: Token) -> Option<SyntaxError> {
        let text = token.text(self.source);
        let next = self.tokens.get(self.at + 1);
        let operand_before = self
            .at
            .checked_sub(1)
            .is_some_and(|before| self.tokens[before].kind.can_end_line());
        if token.kind == Kind::Detached
            && text == "."
            && !operand_before
            && let Some(next) = next.filter(|next| next.start == token.end && is_name(next.kind))
        {
            let called = self
                .tokens
                .get(self.at + 2)
                .is_some_and(|after| after.kind == Kind::CallParen);
            let member = next.text(self.source);
            let read = if called {
                format!("{member}(…)")
            } else {
                member.to_owned()
            };
            return Some(
                SyntaxError::new(
                    token.span().through(next.span()),
                    format!("the section `.{member}` must start a call argument"),
                )
                .help(format!(
                    "write a lambda to name or reuse this value: `|x| x.{read}`"
                )),
            );
        }
        None
    }

    fn unexpected(&self, kind: Kind, text: &str) -> String {
        let mut expected = self.expected.to_vec();
        expected.sort_unstable();
        let expectation = match expected.as_slice() {
            [] => "something else".to_owned(),
            [one] => (*one).to_owned(),
            many => format!("one of {}", many.join(", ")),
        };
        let before = |back: usize| self.at.checked_sub(back).map(|at| self.tokens[at].kind);
        match kind {
            Kind::Bar if expected.contains(&"an expression") => match (before(2), before(1)) {
                (Some(Kind::CallParen | Kind::Comma), Some(Kind::Bar)) => {
                    "a lambda takes one parameter or more: `|_| 3`".to_owned()
                }
                (_, Some(Kind::Bar)) => format!("expected {expectation}, found `{text}`"),
                _ => "a lambda is only allowed as a call argument, as in `xs.map(|x| x + 1)`"
                    .to_owned(),
            },
            Kind::Star if self.is_second_rest() => {
                "a list can have only one rest: use `front.concat(back)` to join lists".to_owned()
            }
            Kind::Eof => format!("expected {expectation} before the end of the file"),
            Kind::Newline => format!("expected {expectation} before the end of the line"),
            _ => format!("expected {expectation}, found `{text}`"),
        }
    }

    fn is_second_rest(&self) -> bool {
        let mut depth = 0_u32;
        for token in self.tokens[..self.at].iter().rev() {
            match token.kind {
                Kind::RBracket | Kind::RParen | Kind::RBrace => depth += 1,
                Kind::LBracket if depth == 0 => return false,
                Kind::LBracket | Kind::LParen | Kind::CallParen | Kind::LBrace | Kind::DotParen => {
                    match depth.checked_sub(1) {
                        Some(outer) => depth = outer,
                        None => return false,
                    }
                }
                Kind::Star if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    fn is_first_on_line(&self, token: Token) -> bool {
        let start = usize::try_from(token.start).expect("spans fit in usize");
        self.source[..start]
            .chars()
            .rev()
            .take_while(|&c| c != '\n')
            .all(|c| c == ' ' || c == '\t')
    }
}

fn apart(text: &str) -> &'static str {
    match text {
        "!" => "write `!ready` to negate a value",
        "==" => "write `[x, ==limit]` to match by equality or `a == b` to compare values",
        "*" => "write `[x, *rest]` for a list rest or `a * b` to multiply values",
        _ => "write `-3` to negate a value or `x - 3` to subtract",
    }
}
