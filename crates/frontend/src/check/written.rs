//! Places in the source text that the tree does not record, such as a field's
//! name or a part of a pattern.

use super::{Checker, Mismatch, ModuleId, ModuleSite, PassError, View};
use crate::ast::Span;

impl Checker<'_> {
    fn source_text(&self, module: ModuleId) -> &str {
        self.cx.source(module).text()
    }

    /// The code at the span, for a help to repeat, or `…` if it is long.
    pub(super) fn quoted(&self, module: ModuleId, span: Span) -> String {
        const SHORT: usize = 40;
        let code = span.text(self.source_text(module));
        if code.contains('\n') || code.chars().count() > SHORT {
            return "…".to_owned();
        }
        code.to_owned()
    }

    /// Mark `word` alone, if the marked code writes it once.
    pub(super) fn mark_word(&self, mut error: PassError, word: &str) -> PassError {
        error.at.span = self.word_within(error.at, word);
        error
    }

    /// The place of `word` in the code at a site, or the whole of that code
    /// unless it writes the word once.
    fn word_within(&self, ModuleSite { module, span }: ModuleSite, word: &str) -> Span {
        let code = span.text(self.source_text(module));
        only(words(code, word)).map_or(span, |at| part(span, at, word))
    }

    /// Mark the one field or tag that the marked code writes and the type it
    /// meets lacks.
    pub(super) fn mark_missing(&self, error: PassError, reason: &Mismatch) -> PassError {
        let Mismatch::NotAmong { tags, row } = reason else {
            return error;
        };
        match (tags.as_slice(), row.view()) {
            ([field], View::Record(..)) => self.mark_field(error, self.symbols.text(*field)),
            ([tag], _) => self.mark_word(error, self.symbols.spelling(*tag)),
            _ => error,
        }
    }

    /// Mark the name of `field` alone, in a marked record or its pattern.
    fn mark_field(&self, mut error: PassError, field: &str) -> PassError {
        let span = error.at.span;
        let code = span.text(self.source_text(error.at.module));
        let names = words(code, field).filter(|&at| names_field(code, at, field));
        if let Some(at) = only(names) {
            error.at.span = part(span, at, field);
        }
        error
    }
}

fn only(mut found: impl Iterator<Item = usize>) -> Option<usize> {
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

fn part(whole: Span, at: usize, word: &str) -> Span {
    let start = usize::try_from(whole.start).expect("u32 fits usize") + at;
    Span::new(start, start + word.len())
}

/// Where `code` writes `word`, and not as a part of a longer one.
fn words<'a>(code: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    let is_letter = |letter: char| letter.is_alphanumeric() || letter == '_';
    code.match_indices(word)
        .map(|(at, _)| at)
        .filter(move |&at| {
            !code[..at].ends_with(is_letter) && !code[at + word.len()..].starts_with(is_letter)
        })
}

/// Whether the word at `at` stands where a record names a field: `{x: …`,
/// `{x.y: …`, `{x, …` or `{x}`.
fn names_field(code: &str, at: usize, word: &str) -> bool {
    let before = code[..at].trim_end();
    let after = code[at + word.len()..].trim_start();
    let begins = before.ends_with(['{', ',']) || code[before.len()..at].contains('\n');
    begins && after.starts_with([':', ',', '}', '.'])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_whole_words() {
        for (code, word, expected) in [
            ("Error(Mising)", "Mising", vec![6]),
            ("Ok(Okay)", "Ok", vec![0]),
            ("0..300", "300", vec![3]),
            ("0..3000", "300", vec![]),
            ("(n, n)", "n", vec![1, 4]),
        ] {
            assert_eq!(words(code, word).collect::<Vec<_>>(), expected, "{code}");
        }
    }

    #[test]
    fn tells_a_field_s_name_from_other_uses() {
        for (code, field, expected) in [
            ("{x: x + 1, *r}", "x", Some(1)),
            ("{a.b: a.b + 1, *r}", "a", Some(1)),
            ("{y, x}", "x", Some(4)),
            ("{y: 1, *x}", "x", None),
            ("{\n  y: 1\n  x: 2\n}", "x", Some(11)),
        ] {
            let mut named = words(code, field).filter(|&at| names_field(code, at, field));
            assert_eq!(named.next(), expected, "{code}");
        }
    }
}
