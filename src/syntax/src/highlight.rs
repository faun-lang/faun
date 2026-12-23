//! Divide code into pieces to colour.

use crate::lex::{self, Kind};

/// What a piece of code is coloured as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Keyword,
    Type,
    Effect,
    Number,
    String,
    Comment,
}

/// Divides `code` into its pieces, in order. Together they are the whole of
/// it, and a piece without a class has no colour of its own.
#[must_use]
pub fn highlight(code: &str) -> Vec<(Option<Class>, &str)> {
    let Ok(tokens) = lex::lex(code) else {
        return vec![(None, code)];
    };
    let mut pieces = Vec::new();
    let mut at = 0;
    for token in tokens {
        let (start, end) = (offset(token.start), offset(token.end));
        if start < at || start == end {
            continue;
        }
        between(&code[at..start], &mut pieces);
        pieces.push((class(token.kind), &code[start..end]));
        at = end;
    }
    between(&code[at..], &mut pieces);
    pieces
}

/// Space between tokens, where a comment runs from `#` to the line's end.
fn between<'a>(mut text: &'a str, pieces: &mut Vec<(Option<Class>, &'a str)>) {
    while let Some(hash) = text.find('#') {
        let end = text[hash..]
            .find('\n')
            .map_or(text.len(), |length| hash + length);
        pieces.push((None, &text[..hash]));
        pieces.push((Some(Class::Comment), &text[hash..end]));
        text = &text[end..];
    }
    pieces.push((None, text));
}

const fn class(kind: Kind) -> Option<Class> {
    match kind {
        Kind::KwIf
        | Kind::KwThen
        | Kind::KwElse
        | Kind::KwIs
        | Kind::KwReturn
        | Kind::KwPackage
        | Kind::KwImport
        | Kind::KwExport
        | Kind::KwWhere
        | Kind::KwExpect => Some(Class::Keyword),
        Kind::TypeIdent => Some(Class::Type),
        Kind::EffectIdent => Some(Class::Effect),
        Kind::Number | Kind::Decimal => Some(Class::Number),
        Kind::Char | Kind::StrStart | Kind::StrText | Kind::StrEnd => Some(Class::String),
        _ => None,
    }
}

fn offset(at: u32) -> usize {
    usize::try_from(at).expect("u32 fits usize")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pieces_are_the_whole_code() {
        let code = "size : List(a) -> Nat # count\nsize(\"${n}\") ";
        let pieces = highlight(code);
        let text: String = pieces.iter().map(|(_, text)| *text).collect();
        assert_eq!(text, code);
        assert!(pieces.contains(&(Some(Class::Comment), "# count")));
        assert!(pieces.contains(&(Some(Class::Type), "List")));
    }
}
