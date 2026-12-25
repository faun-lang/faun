use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    /// The unexpected token follows the keyword, which was read as a name.
    pub(super) fn keyword(&self) -> Option<SyntaxError> {
        if self.at == self.code.line || self.kind(-1) != Some(Kind::Ident) {
            return None;
        }
        let word = self.text(-1);
        let fix = if self.begins_line(-1) {
            self.declaration_keyword(word)
                .or_else(|| self.expression_keyword(word))
        } else {
            self.expression_keyword(word)
        }?;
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
        let open = self.opener().map(|open| self.code.tokens[open].kind);
        let in_list = matches!(open, Some(Kind::CallParen | Kind::LBracket | Kind::LBrace));
        let begins_line = self.begins_line(-1);
        let begins_value = begins_line || !self.kind(-2).is_some_and(Kind::ends_operand);
        Some(match word {
            "match" | "case" | "switch" if !in_list => {
                fixes::match_with_is(self.code.operand_from(self.at).map(bare))
            }
            "not" if self.at > self.code.line + 1 && self.kind(-2) == Some(Kind::KwIs) => {
                fixes::negate_test(self.negated_test().as_deref())
            }
            "not" => fixes::write_not(self.negated(self.at).as_deref()),
            "for" if !in_list => fixes::map_or_fold(self.loop_after(self.at)),
            "while" if !in_list => fixes::write_recursion(),
            "elif" | "elsif" | "elseif" if begins_line => fixes::write_another_if(),
            "let" | "var" | "val" | "const" if self.kind(1) == Some(Kind::Eq) => {
                fixes::bind_in_block(self.bound_at(self.at))
            }
            "try" if begins_value && self.tries_value() => {
                let bound = usize::from(self.kind(1) == Some(Kind::Eq)) * 2;
                fixes::return_early_after(self.code.operand_from(self.at + bound))
            }
            "try" | "catch" if begins_value && self.begins_attempt() => fixes::match_result(),
            "throw" | "raise" if begins_value && !in_list => {
                fixes::return_error(self.thrown().as_deref())
            }
            "assert" if begins_value && !in_list => {
                fixes::write_expect(self.code.value_after(self.at - 1).as_deref())
            }
            "new" if begins_value && self.kind(0) == Some(Kind::TypeIdent) => {
                fixes::remove_new(self.code.operand_from(self.at))
            }
            _ => return None,
        })
    }

    /// `try f(x)`, where the file has no function `try`.
    fn tries_value(&self) -> bool {
        matches!(self.kind(0), Some(Kind::Ident | Kind::TypeIdent))
            && !self.code.defines(self.text(-1))
    }

    /// `try {` or `try (`, where the file has no function `try`.
    fn begins_attempt(&self) -> bool {
        matches!(self.kind(0), Some(Kind::LBrace | Kind::LParen))
            && !self.code.defines(self.text(-1))
    }

    /// `"text"` for `"text"`, and for `new Error("text")`.
    fn thrown(&self) -> Option<String> {
        let first = self.at + usize::from(self.text(0) == "new");
        let is_error = self.code.kind_at(first) == Kind::TypeIdent
            && self.code.kind_at(first + 1) == Kind::CallParen;
        if is_error {
            return self.code.inside(first + 1);
        }
        self.code
            .translated(first, self.code.expression_end(first)?)
            .map(|written| bare(&written).to_owned())
    }
}

/// `x` for `(x)`.
pub(crate) fn bare(value: &str) -> &str {
    match value
        .strip_prefix('(')
        .and_then(|inner| inner.strip_suffix(')'))
    {
        Some(inner) if !inner.contains([',', '(', ')']) => inner,
        _ => value,
    }
}
