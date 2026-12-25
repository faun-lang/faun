//! Explains characters that Faun doesn't use, such as `;`, and the marks that
//! begin a comment in other languages.

use super::Unexpected;
use super::numbers::unreadable_number;
use super::operators::METHODS;
use crate::code::{index, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::{fixes, foreign, tokens};

impl Unexpected<'_> {
    /// Explains `// text`, `/* text */` and `-- text`. The parser reads
    /// `-- a b` as `-(-a)` and stops at the `b`, so this checks where the row
    /// begins too.
    pub(super) fn comment(&self) -> Option<SyntaxError> {
        let row = (self.code.line..=self.at)
            .rev()
            .find(|&at| self.code.begins_row(at));
        // `x -- text here` is read as `x - (-text)`, and stops at the `here`.
        let is_apart = |at: usize| {
            self.code.text_at(at) == "-"
                && !self.code.touches_next(at - 1)
                && self.code.touches_next(at)
                && !self.code.touches_next(at + 1)
        };
        let after_code = row.and_then(|row| (row + 1..self.at).find(|&at| is_apart(at)));
        let places = [self.at.checked_sub(1), Some(self.at), row, after_code];
        places.into_iter().flatten().find_map(|at| {
            let mark = self.pair(at)?;
            let written = mark.shown()?;
            // `a // b` divides in Python.
            let is_comment =
                matches!(written, "/*" | "--") || written == "//" && self.code.begins_row(at);
            is_comment.then(|| {
                Some(SyntaxError::new(
                    mark.span()?,
                    foreign::comment_mark(written),
                ))
            })?
        })
    }

    pub(super) fn unreadable(&self) -> SyntaxError {
        let text = self.text(0);
        let message = match text.chars().next() {
            None => return self.unterminated_string(),
            Some('\'') => return self.unreadable_character(),
            Some('0'..='9') => unreadable_number(text),
            Some(';') if self.ends_row(0) => tokens::semicolon_after_line(),
            Some(';') => tokens::semicolon_between_lines(),
            Some('`') => self.backtick(),
            Some('\\') if self.kind(1) == Kind::Ident => self.backslash(),
            Some('~') if self.begins_operand(1) => {
                let negated = self.negated(self.at + 1);
                tokens::tilde(fixes::write_not(negated.as_deref()))
            }
            Some(character) => tokens::unknown_character(character),
        };
        self.here(message)
    }

    /// Explains the string `` `a ${b}` `` of JavaScript, and the function call
    /// `` a `mod` b `` of Haskell.
    fn backtick(&self) -> Message {
        if !self.follows_operand() || self.text(2) != "`" {
            return tokens::backtick(fixes::write_double_quotes(self.template()));
        }
        let function = self.text(1);
        let operands = || {
            let left = self.code.operand_before(self.at)?.shown()?;
            Some([left, self.code.operand_from(self.at + 3)?.shown()?])
        };
        let [left, right] = operands().unwrap_or(["a", "b"]);
        tokens::backtick(match function {
            "mod" | "rem" => fixes::write_remainder(Some(&format!("{left} % {right}"))),
            "div" => fixes::write_division(Some(&format!("{left} / {right}"))),
            "elem" => fixes::call_method(&format!("{right}.contains({left})")),
            _ if METHODS.contains(&function) && !self.code.defines(function) => {
                fixes::call_method(&format!("{left}.{function}({right})"))
            }
            _ => fixes::call_function(&format!("{function}({left}, {right})")),
        })
    }

    /// Returns the text up to the next backtick, if a string can contain it.
    fn template(&self) -> Option<&str> {
        let start = index(self.code.tokens[self.at].end);
        let (text, _) = self.code.source.get(start..)?.split_once('`')?;
        (is_short(text) && !text.contains(['"', '\\'])).then_some(text)
    }
}
