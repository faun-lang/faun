//! Places in the source text that the tree does not record, such as a field's
//! name or a part of a pattern.

use super::{Checker, Mismatch, ModuleId, ModuleSite, PassError, View, h, n};
use crate::ast::{self, Span};

impl Checker<'_> {
    fn source_text(&self, module: ModuleId) -> &str {
        self.cx.source(module).text()
    }

    /// The code at the span, to quote in a help. Code that is long or has
    /// several lines becomes `…`.
    pub(super) fn quoted(&self, module: ModuleId, span: Span) -> String {
        const SHORT: usize = 40;
        let code = span.text(self.source_text(module));
        if code.contains('\n') || code.chars().count() > SHORT {
            return "…".to_owned();
        }
        code.to_owned()
    }

    /// The call to suggest when values follow a function on its line. For
    /// `f x y`, it is `f(x, y)`.
    pub(super) fn call_without_parentheses(&self, module: ModuleId, head: Span) -> Option<String> {
        let source = self.source_text(module);
        let length = u32::try_from(source.len()).expect("a source has u32 offsets");
        let mut arguments = Vec::new();
        let mut rest = Span {
            start: head.end,
            end: length,
        };
        loop {
            let spaces = rest.text(source).bytes().take_while(|&byte| byte == b' ');
            rest.start += u32::try_from(spaces.count()).expect("a source has u32 offsets");
            let begins = |expression: &h::Expr| expression.span.start == rest.start;
            let Some(argument) = self.program.find_expression(module, begins) else {
                break;
            };
            arguments.push(self.quoted(module, argument.span));
            rest.start = argument.span.end;
        }
        let function = self.quoted(module, head);
        (!arguments.is_empty()).then(|| format!("{function}({})", arguments.join(", ")))
    }

    /// The field names of the record that `data` wraps, in the order it
    /// declares them. The record's type doesn't keep that order, so this parses
    /// the source again.
    pub(super) fn declared_fields(&self, data: &n::Data) -> Vec<&str> {
        let source = self.source_text(data.module);
        let (module, _) = faun_syntax::parse_lenient(source);
        let tree = &module.tree;
        let declared = module.items.iter().find_map(|item| match item {
            ast::Item::Data(written) if written.span == data.span => Some(written.representation),
            _ => None,
        });
        let field = match declared {
            Some(ast::DataRepresentation::Wrapper(field)) => Some(field),
            Some(ast::DataRepresentation::Sum(constructors)) => tree[constructors]
                .first()
                .and_then(|only| tree[only.fields].first())
                .copied(),
            None => None,
        };
        match field.map(|field| &tree[field]) {
            Some(ast::Type::Record { fields, .. }) => tree[*fields]
                .iter()
                .map(|field| field.name.text(source))
                .collect(),
            _ => Vec::new(),
        }
    }

    /// The part of the span before `end`, if its code ends with `end`.
    pub(super) fn span_before(&self, module: ModuleId, span: Span, end: &str) -> Option<Span> {
        let kept = span.text(self.source_text(module)).strip_suffix(end)?;
        (!kept.is_empty()).then(|| part(span, 0, kept))
    }

    /// Narrows the error to `word`, if the marked code contains the word
    /// exactly once.
    pub(super) fn mark_word(&self, mut error: PassError, word: &str) -> PassError {
        error.at.span = self.word_within(error.at, word);
        error
    }

    /// The place of `word` in the code at a site. If the code doesn't contain
    /// the word exactly once, this is the whole span.
    fn word_within(&self, ModuleSite { module, span }: ModuleSite, word: &str) -> Span {
        let code = span.text(self.source_text(module));
        only(words(code, word)).map_or(span, |at| part(span, at, word))
    }

    /// The places of the two ends of a range in a pattern, such as `1..9`. An
    /// end is the whole pattern if it isn't a plain number or character, or if
    /// the pattern doesn't have exactly one range.
    pub(super) fn range_ends(&self, ModuleSite { module, span }: ModuleSite) -> [Span; 2] {
        let code = span.text(self.source_text(module));
        let Some(dots) = only(code.match_indices("..").map(|(at, _)| at)) else {
            return [span; 2];
        };
        let start = literal_before(&code[..dots]);
        let end = literal_after(&code[dots + 2..]);
        [(dots - start.len(), start), (dots + 2, end)].map(|(at, end)| match end {
            "" => span,
            end => part(span, at, end),
        })
    }

    /// Narrows the error to the field or tag that the marked code has and the
    /// expected type lacks, if there is only one.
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

    /// Narrows the error to the name of `field`, in a record or the pattern of
    /// a record.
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

/// The number or character that `code` ends in, or nothing.
fn literal_before(code: &str) -> &str {
    let Some(inner) = code.strip_suffix('\'') else {
        return &code[code.trim_end_matches(is_in_number).len()..];
    };
    match inner.rfind('\'') {
        Some(open) if !inner[..open].ends_with('\\') => &code[open..],
        _ => "",
    }
}

/// The number or character that `code` starts with, or nothing.
fn literal_after(code: &str) -> &str {
    let Some(inner) = code.strip_prefix('\'') else {
        return &code[..code.len() - code.trim_start_matches(is_in_number).len()];
    };
    let mut is_escaped = false;
    let close = inner.find(|letter| {
        let closes = letter == '\'' && !is_escaped;
        is_escaped = letter == '\\' && !is_escaped;
        closes
    });
    close.map_or("", |close| &code[..close + 2])
}

const fn is_in_number(letter: char) -> bool {
    letter.is_ascii_alphanumeric() || matches!(letter, '_' | '-')
}

fn only(mut found: impl Iterator<Item = usize>) -> Option<usize> {
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

fn part(whole: Span, at: usize, word: &str) -> Span {
    let start = usize::try_from(whole.start).expect("u32 fits usize") + at;
    Span::new(start, start + word.len())
}

/// The places where `code` contains `word` as a whole word.
fn words<'a>(code: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    let is_letter = |letter: char| letter.is_alphanumeric() || letter == '_';
    code.match_indices(word)
        .map(|(at, _)| at)
        .filter(move |&at| {
            !code[..at].ends_with(is_letter) && !code[at + word.len()..].starts_with(is_letter)
        })
}

/// Returns whether the word at `at` is the name of a record's field, as in
/// `{x: …`, `{x.y: …`, `{x, …` or `{x}`.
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
    fn reads_the_ends_of_a_range() {
        for (code, start, end) in [
            ("0..300", "0", "300"),
            ("[-3..0xff]", "-3", "0xff"),
            ("Ok('('..'é')", "'('", "'é'"),
            (r"'\u{80}'..'\''", r"'\u{80}'", r"'\''"),
            (r"'\''..'z'", "", "'z'"),
            ("_.. ", "_", ""),
        ] {
            let (before, after) = code.split_once("..").expect("a range");
            let ends = (literal_before(before), literal_after(after));
            assert_eq!(ends, (start, end), "{code}");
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
