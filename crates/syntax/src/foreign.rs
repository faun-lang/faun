//! Recognises what is written as another language would write it.

use super::error::{Advised, SyntaxError};
use super::lex::Kind;
use super::unexpected::Unexpected;

impl Unexpected<'_> {
    /// The unexpected token follows the keyword, which was read as a name.
    pub(crate) fn foreign(&self) -> Option<SyntaxError> {
        let is_word = self.at > self.line && self.kind(-1) == Some(Kind::Ident);
        let word = self.text(-1);
        let help = match word {
            "for" => "call a list's method: `xs.map(|x| …)` or `xs.fold(start, |total, x| …)`",
            "while" => "write a function that calls itself",
            _ => return None,
        };
        (is_word && self.begins_operand(0)).then(|| {
            SyntaxError::new(self.span(-1, -1), format!("unknown keyword `{word}`"))
                .note("there are no loops in Faun")
                .help(help)
        })
    }
}
