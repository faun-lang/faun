//! Explains keywords of other languages, such as `while` and `throw`.

use super::Unexpected;
use crate::code::Part;
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    /// Explains the `while` of `while x < 3`. The parser reads it as a name
    /// and stops at the token after it.
    pub(super) fn keyword(&self) -> Option<SyntaxError> {
        if self.at == self.code.line || self.kind(-1) != Kind::Ident {
            return None;
        }
        let word = self.text(-1);
        let declares = self.code.begins_line(self.at - 1);
        let fix = declares
            .then(|| self.declaration_keyword(word))
            .flatten()
            .or_else(|| self.expression_keyword(word))?;
        let message = match word {
            "not" => foreign::unknown_operator(word, Some(fix)),
            "for" | "while" => foreign::unknown_loop(word, fix),
            _ => foreign::unknown_keyword(word, fix),
        };
        Some(SyntaxError::new(self.span(-1, -1), message))
    }

    fn expression_keyword(&self, word: &str) -> Option<Fix> {
        if !self.begins_operand(0) {
            return None;
        }
        let begins_line = self.code.begins_line(self.at - 1);
        let begins_value = begins_line || !self.kind(-2).ends_operand();
        let is_type = self.kind(0) == Kind::TypeIdent;
        let begins_group = matches!(self.kind(0), Kind::LBrace | Kind::LParen);
        let operand = |first| self.code.operand_from(first).and_then(Part::shown);
        Some(match word {
            "not" if self.at > self.code.line + 1 && self.kind(-2) == Kind::KwIs => {
                fixes::negate_test(self.negated_test().as_deref())
            }
            "not" => fixes::write_not(self.negated(self.at).as_deref()),
            "elif" | "elsif" | "elseif" if begins_line => fixes::write_another_if(),
            "let" | "var" | "val" | "const" if self.kind(1) == Kind::Eq => {
                fixes::bind_in_block(self.bound_at(self.at))
            }
            "try"
                if begins_value
                    && (is_type || self.kind(0) == Kind::Ident)
                    && !self.code.defines(word) =>
            {
                // `try x = f(y)`
                let is_binding = self.kind(1) == Kind::Eq;
                fixes::return_early_after(operand(self.at + if is_binding { 2 } else { 0 }))
            }
            "try" | "catch" if begins_value && begins_group && !self.code.defines(word) => {
                fixes::match_result()
            }
            "new" if begins_value && is_type => fixes::remove_new(operand(self.at)),
            _ if self.is_in_list() => return None,
            "match" | "case" | "switch" => fixes::match_with_is(operand(self.at).map(ungrouped)),
            "for" => fixes::map_or_fold(self.loop_after(self.at)),
            "while" => fixes::write_recursion(),
            "throw" | "raise" if begins_value => fixes::return_error(self.thrown().as_deref()),
            "assert" if begins_value => {
                fixes::write_expect(self.code.value_after(self.at - 1).as_deref())
            }
            _ => return None,
        })
    }

    /// Whether the token is in a call, a list or a record. In `[a, for x]`, a
    /// missing comma is more likely than a loop.
    fn is_in_list(&self) -> bool {
        self.opener().is_some_and(|open| {
            matches!(
                self.code.kind_at(open),
                Kind::CallParen | Kind::LBracket | Kind::LBrace
            )
        })
    }

    /// Returns `"text"` for `throw "text"` and `throw new Error("text")`.
    fn thrown(&self) -> Option<String> {
        let first = self.at + usize::from(self.text(0) == "new");
        let name = self.code.text_at(first);
        let is_error = (name.ends_with("Error") || name.ends_with("Exception"))
            && self.code.kind_at(first + 1) == Kind::CallParen;
        if is_error {
            return self.code.inside(first + 1)?.translated();
        }
        let value = self.code.expression_from(first)?.translated()?;
        Some(ungrouped(&value).to_owned())
    }
}

/// Returns `x` for `(x)`.
fn ungrouped(value: &str) -> &str {
    value
        .strip_prefix('(')
        .and_then(|inner| inner.strip_suffix(')'))
        .filter(|inner| !inner.contains([',', '(', ')']))
        .unwrap_or(value)
}
