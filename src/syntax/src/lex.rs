//! Splits a file into tokens.
//!
//! Space separates tokens and is otherwise ignored, as is a comment, from `#`
//! to the end of its line. A new line is space too: the parser decides where an
//! expression ends. Three choices depend on what is around a character, and
//! `Context` lists them.

use super::ast::Span;
use super::code::index;
pub use super::token::{Kind, Token};
pub use faun_diagnostics::BYTE_ORDER_MARK;
use faun_diagnostics::syntax::tokens::source_too_large;
use std::ops::Range;

listed! {
    /// A choice that depends on what is around a character.
    enum Context {
        /// The `(` of `f(x)` touches the `f`, so it begins a call. The one of
        /// `f (x)` doesn't.
        Call,
        /// The `!` of `print!` is part of the name. The one of `a!=b` isn't.
        EffectMark,
        /// The `}` of `"${x}"` ends the code in the string, where the one of
        /// `{x: 1}` ends a record.
        Interpolation,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTooLarge;

impl std::fmt::Display for SourceTooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&source_too_large().text)
    }
}

impl std::error::Error for SourceTooLarge {}

/// Splits a file into tokens. What isn't a token becomes a [`Kind::Error`].
///
/// # Errors
///
/// Returns an error for a source of 4 GiB or more, because a token stores its
/// place in 32 bits.
pub fn lex(source: &str) -> Result<Vec<Token>, SourceTooLarge> {
    if u32::try_from(source.len()).is_err() {
        return Err(SourceTooLarge);
    }
    let has_mark = source.starts_with(BYTE_ORDER_MARK);
    let lexer = Lexer {
        source,
        at: if has_mark {
            BYTE_ORDER_MARK.len_utf8()
        } else {
            0
        },
        // Few files have more than one token for every two bytes.
        tokens: Vec::with_capacity(source.len() / 2 + 1),
        in_interpolation: false,
    };
    Ok(lexer.run())
}

struct Lexer<'a> {
    source: &'a str,
    /// The index of the next byte to read.
    at: usize,
    tokens: Vec<Token>,
    /// Whether the next byte is between a string's `${` and its `}`.
    in_interpolation: bool,
}

impl Lexer<'_> {
    fn run(mut self) -> Vec<Token> {
        while let Some(first) = self.byte(0) {
            let start = self.at;
            let kind = match first {
                b' ' | b'\t' | b'\n' | b'\r' => {
                    self.at += 1;
                    continue;
                }
                b'"' | b'{' | b'#' if self.in_interpolation => {
                    self.nested(first);
                    continue;
                }
                b'#' => {
                    self.eat_while(is_in_line);
                    continue;
                }
                b'"' => {
                    self.at += 1;
                    self.push(Kind::StrStart, start);
                    self.string();
                    continue;
                }
                b'}' if self.holds(Context::Interpolation) => {
                    self.at += 1;
                    self.push(Kind::InterpolationEnd, start);
                    self.in_interpolation = false;
                    self.string();
                    continue;
                }
                b'\'' => self.character(),
                b'0'..=b'9' => self.number(),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.word(first),
                _ => self.punctuation(first),
            };
            self.push(kind, start);
        }
        self.push(Kind::Eof, self.at);
        self.tokens
    }

    /// Whether `rule` holds at the next byte.
    #[inline]
    fn holds(&self, rule: Context) -> bool {
        match rule {
            Context::Call => self
                .tokens
                .last()
                .is_some_and(|last| last.end == offset(self.at) && last.kind.ends_operand()),
            Context::EffectMark => self.byte(0) == Some(b'!') && self.byte(1) != Some(b'='),
            Context::Interpolation => self.in_interpolation,
        }
    }

    /// Returns the byte `ahead` of the next one, without reading it.
    #[inline]
    fn byte(&self, ahead: usize) -> Option<u8> {
        self.source.as_bytes().get(self.at + ahead).copied()
    }

    fn push(&mut self, kind: Kind, start: usize) {
        self.tokens.push(Token {
            kind,
            start: offset(start),
            end: offset(self.at),
        });
    }

    /// Returns whether it read any byte.
    #[inline]
    fn eat_while(&mut self, belongs: impl Fn(u8) -> bool) -> bool {
        let rest = &self.source.as_bytes()[self.at..];
        let length = rest.iter().take_while(|&&byte| belongs(byte)).count();
        self.at += length;
        length > 0
    }

    /// Reads one character, which can be several bytes. Returns `false` at the
    /// end of the file.
    fn eat_character(&mut self) -> bool {
        let next = self.source[self.at..].chars().next();
        self.at += next.map_or(0, char::len_utf8);
        next.is_some()
    }

    /// Reads a `"`, `{` or `#` in an interpolation, which can't contain one. A
    /// quote could begin a string or end the one around it, so lexing continues
    /// at the next line.
    fn nested(&mut self, first: u8) {
        let start = self.at;
        self.at += 1;
        self.push(Kind::Nested, start);
        if first == b'"' {
            self.in_interpolation = false;
            self.eat_while(is_in_line);
        }
    }

    /// Reads the text of a string up to its closing quote or its next `${`, and
    /// that quote or `${`.
    fn string(&mut self) {
        let start = self.at;
        let end = loop {
            match self.byte(0) {
                Some(b'"') => break Kind::StrEnd,
                Some(b'$') if self.byte(1) == Some(b'{') => break Kind::InterpolationStart,
                // An escape such as `\"` doesn't end the string.
                Some(b'\\') => {
                    self.at += 1;
                    self.eat_character();
                }
                Some(_) => self.at += 1,
                None => break Kind::Error,
            }
        };
        if self.at > start {
            self.push(Kind::StrText, start);
        }
        let start = self.at;
        self.at += match end {
            Kind::StrEnd => 1,
            Kind::InterpolationStart => 2,
            _ => 0,
        };
        self.push(end, start);
        self.in_interpolation = end == Kind::InterpolationStart;
    }

    /// Reads `'a'`, `'\n'` or `'\u{e9}'`.
    fn character(&mut self) -> Kind {
        let start = self.at;
        let kind = self.quoted_character();
        let written = &self.source[start..self.at];
        if self.in_interpolation && written.contains(['"', '{', '}']) {
            Kind::Nested
        } else {
            kind
        }
    }

    fn quoted_character(&mut self) -> Kind {
        self.at += 1;
        match self.byte(0) {
            None | Some(b'\'' | b'\n' | b'\r') => return Kind::Error,
            Some(b'\\') => {
                self.at += 1;
                // `literal` checks later that the escape is a valid one.
                if let Some(length) = self.unicode_escape_length() {
                    self.at += length;
                } else if !self.eat_character() {
                    return Kind::Error;
                }
            }
            Some(_) => {
                self.eat_character();
            }
        }
        if self.byte(0) != Some(b'\'') {
            return Kind::Error;
        }
        self.at += 1;
        Kind::Char
    }

    /// Returns 5 before `u{e9}`, and `None` if no such escape is next.
    fn unicode_escape_length(&self) -> Option<usize> {
        let digits = self.source.as_bytes()[self.at..].strip_prefix(b"u{")?;
        let count = digits.iter().position(|byte| !byte.is_ascii_hexdigit())?;
        (count > 0 && digits[count] == b'}').then_some(b"u{}".len() + count)
    }

    fn number(&mut self) -> Kind {
        let kind = match (self.byte(0), self.byte(1)) {
            (Some(b'0'), Some(b'x')) => self.digits_after_prefix(|byte| byte.is_ascii_hexdigit()),
            (Some(b'0'), Some(b'b')) => {
                self.digits_after_prefix(|byte| matches!(byte, b'0' | b'1'))
            }
            _ => self.decimal_number(),
        };
        // `1True` is an error, not a number and a name.
        if kind != Kind::MissingExponentDigits && self.eat_while(is_word_byte) {
            return Kind::Error;
        }
        kind
    }

    /// Reads a number such as `0xff` or `0b101`.
    fn digits_after_prefix(&mut self, is_digit: impl Fn(u8) -> bool) -> Kind {
        self.at += 2;
        if self.eat_while(is_digit) {
            Kind::Number
        } else {
            Kind::Error
        }
    }

    /// Reads `12`, `1.5` or `1e-4`.
    fn decimal_number(&mut self) -> Kind {
        let is_digit = |byte: u8| byte.is_ascii_digit();
        let mut kind = Kind::Number;
        self.eat_while(is_digit);
        // The `.` of `2.pow(k)` and of `1..3` isn't part of the number.
        if self.byte(0) == Some(b'.') && self.byte(1).is_some_and(is_digit) {
            self.at += 1;
            self.eat_while(is_digit);
            kind = Kind::Decimal;
        }
        if matches!(self.byte(0), Some(b'e' | b'E')) {
            self.at += 1;
            if matches!(self.byte(0), Some(b'+' | b'-')) {
                self.at += 1;
            }
            if !self.eat_while(is_digit) {
                return Kind::MissingExponentDigits;
            }
            kind = Kind::Decimal;
        }
        kind
    }

    // Each bit marks one byte of an identifier. A fixed-width loop lets LLVM
    // compare all 16 bytes at once. Scan the final short slice one byte at a time.
    #[inline]
    fn eat_word(&mut self) {
        while let Some(chunk) = self.source.as_bytes()[self.at..].first_chunk::<16>() {
            let mut mask = 0_u16;
            for (i, &byte) in chunk.iter().enumerate() {
                mask |= u16::from(is_word_byte(byte)) << i;
            }
            let n = index(mask.trailing_ones());
            self.at += n;
            if n < 16 {
                return;
            }
        }
        self.eat_while(is_word_byte);
    }

    /// Reads a keyword, a name or a type identifier.
    #[inline]
    fn word(&mut self, first: u8) -> Kind {
        let start = self.at;
        self.at += 1;
        self.eat_word();
        if first.is_ascii_uppercase() {
            return Kind::TypeIdent;
        }
        match &self.source.as_bytes()[start..self.at] {
            b"_" => Kind::Wild,
            b"if" => Kind::KwIf,
            b"then" => Kind::KwThen,
            b"else" => Kind::KwElse,
            b"is" => Kind::KwIs,
            b"return" => Kind::KwReturn,
            b"package" => Kind::KwPackage,
            b"import" => Kind::KwImport,
            b"export" => Kind::KwExport,
            b"where" => Kind::KwWhere,
            b"expect" => Kind::KwExpect,
            _ if self.holds(Context::EffectMark) => {
                self.at += 1;
                Kind::EffectIdent
            }
            _ => Kind::Ident,
        }
    }

    fn punctuation(&mut self, first: u8) -> Kind {
        if first == b'(' {
            let is_call = self.holds(Context::Call);
            self.at += 1;
            return if is_call {
                Kind::CallParen
            } else {
                Kind::LParen
            };
        }
        if let Some(kind) = self.byte(1).and_then(|next| of_two_bytes(first, next)) {
            self.at += 2;
            return kind;
        }
        if let Some(kind) = of_one_byte(first) {
            self.at += 1;
            return kind;
        }
        // The character can be several bytes, such as `é`.
        self.eat_character();
        Kind::Error
    }
}

const fn of_two_bytes(first: u8, second: u8) -> Option<Kind> {
    Some(match (first, second) {
        (b'-', b'>') => Kind::Arrow,
        (b'=', b'>') => Kind::FatArrow,
        (b'=', b'=') => Kind::EqEq,
        (b'!', b'=') => Kind::Ne,
        (b'<', b'=') => Kind::Le,
        (b'<', b'<') => Kind::Shl,
        (b'>', b'=') => Kind::Ge,
        (b'>', b'>') => Kind::Shr,
        _ => return None,
    })
}

const fn of_one_byte(written: u8) -> Option<Kind> {
    Some(match written {
        b')' => Kind::RParen,
        b'[' => Kind::LBracket,
        b']' => Kind::RBracket,
        b'{' => Kind::LBrace,
        b'}' => Kind::RBrace,
        b'.' => Kind::Dot,
        b',' => Kind::Comma,
        b':' => Kind::Colon,
        b'=' => Kind::Eq,
        b'<' => Kind::Lt,
        b'>' => Kind::Gt,
        b'+' => Kind::Plus,
        b'-' => Kind::Minus,
        b'*' => Kind::Star,
        b'/' => Kind::Slash,
        b'%' => Kind::Percent,
        b'&' => Kind::Amp,
        b'|' => Kind::Bar,
        b'^' => Kind::Caret,
        b'!' => Kind::Bang,
        b'?' => Kind::Question,
        _ => return None,
    })
}

/// Returns the comments of `source`, each from its `#` to the end of its line.
/// They are in the space between `tokens`.
///
/// # Panics
///
/// Panics if [`lex`] didn't return `tokens` for `source`.
pub fn comments<'a>(source: &'a str, tokens: &'a [Token]) -> impl Iterator<Item = Span> + 'a {
    let ends = std::iter::once(0).chain(tokens.iter().map(|token| token.end));
    let starts = tokens.iter().map(|token| token.start);
    ends.zip(starts)
        .flat_map(|(start, end)| comments_in(source, index(start)..index(end)))
}

fn comments_in(source: &str, space: Range<usize>) -> impl Iterator<Item = Span> {
    let mut rest = space;
    std::iter::from_fn(move || {
        let start = rest.start + source[rest.clone()].find('#')?;
        let length = source[start..rest.end].find(['\n', '\r']);
        rest.start = length.map_or(rest.end, |length| start + length);
        Some(Span::new(start, rest.start))
    })
}

/// [`lex`] has checked that the source is smaller than 4 GiB.
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "the source's length is checked against `u32` before it is lexed"
)]
const fn offset(at: usize) -> u32 {
    at as u32
}

const fn is_in_line(byte: u8) -> bool {
    !matches!(byte, b'\n' | b'\r')
}

const fn is_word_byte(byte: u8) -> bool {
    (byte | 0x20).is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_'
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::INVARIANT;

    fn kinds(src: &str) -> Vec<Kind> {
        lex(src).unwrap().into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn names_end_at_any_byte_of_a_chunk() {
        for length in 1..=49 {
            let name = "x".repeat(length);
            let effect = format!("{name}!");
            let input = format!("{name}!=0 {effect}() {name}");
            let tokens = lex(&input).unwrap();
            assert_eq!(tokens[0].text(&input), name);
            assert_eq!(tokens[1].kind, Kind::Ne);
            assert_eq!(tokens[3].text(&input), effect);
            assert_eq!(tokens[4].kind, Kind::CallParen);
            assert_eq!(tokens[6].text(&input), name);
        }
    }

    #[test]
    fn context_rules_are_the_listed_three() {
        let names: Vec<String> = Context::ALL
            .iter()
            .map(|rule| format!("{rule:?}"))
            .collect();
        assert_eq!(
            names,
            ["Call", "EffectMark", "Interpolation"],
            "{INVARIANT}"
        );
    }

    #[test]
    fn strings_interpolate_ordinary_tokens() {
        assert_eq!(
            kinds(r#""a${x}b""#),
            [
                Kind::StrStart,
                Kind::StrText,
                Kind::InterpolationStart,
                Kind::Ident,
                Kind::InterpolationEnd,
                Kind::StrText,
                Kind::StrEnd,
                Kind::Eof
            ]
        );
        assert_eq!(kinds(r#""${'#'}""#)[2], Kind::Char);
        assert_eq!(
            kinds(r#""\"\${""#),
            [Kind::StrStart, Kind::StrText, Kind::StrEnd, Kind::Eof]
        );
    }

    #[test]
    fn an_interpolation_contains_no_quote_or_brace() {
        for (source, nested) in [
            (r#""${{x: 1}.x} z""#, 2),
            (r#""${x # y} z""#, 3),
            (r#""${'"'} z""#, 2),
            (r#""${'\u{e9}'} z""#, 2),
        ] {
            let kinds = kinds(source);
            assert_eq!(kinds[nested], Kind::Nested, "{source}");
            let end = kinds
                .iter()
                .position(|&kind| kind == Kind::InterpolationEnd);
            assert_eq!(
                kinds[end.expect("an interpolation's end")..],
                [
                    Kind::InterpolationEnd,
                    Kind::StrText,
                    Kind::StrEnd,
                    Kind::Eof
                ],
                "{source}"
            );
        }
        assert_eq!(
            kinds("\"<${f(\"<${n}>\")}>\"\ng")[5..],
            [Kind::Nested, Kind::Ident, Kind::Eof]
        );
        assert_eq!(
            kinds("(\"${f({a})}\"\ng)")[7..],
            [
                Kind::InterpolationEnd,
                Kind::StrText,
                Kind::StrEnd,
                Kind::Ident,
                Kind::RParen,
                Kind::Eof
            ]
        );
    }

    /// Matches a string with its interpolations. An editor whose expressions
    /// have look-ahead can use `"(?:[^"\\$]|\\.|\$(?!\{)|\$\{[^"{}]*\})*"`.
    const STRING: &str = r#"^"(?:[^"\\$]|\\[\s\S]|\$+(?:[^"\\${]|\\[\s\S]|\{[^"{}]*\}))*\$*""#;

    #[test]
    fn one_regular_expression_reads_every_string() {
        let string = regex_lite::Regex::new(STRING).expect("a regular expression");
        let mut strings = 0;
        for (path, source) in crate::ebnf::repository_sources() {
            if crate::parse(&source).is_err() {
                continue;
            }
            let tokens = lex(&source).expect("a small source");
            let starts = tokens.iter().filter(|token| token.kind == Kind::StrStart);
            let ends = tokens.iter().filter(|token| token.kind == Kind::StrEnd);
            for (start, end) in starts.zip(ends) {
                let from = usize::try_from(start.start).expect("u32 fits usize");
                let written = Span::new(from, usize::try_from(end.end).expect("u32 fits usize"));
                let found = string.find(&source[from..]).map(|found| found.as_str());
                assert_eq!(found, Some(written.text(&source)), "{path}: {INVARIANT}");
                strings += 1;
            }
        }
        assert!(strings > 1_000, "the repository's strings are found");
    }

    #[test]
    fn lexes_dot_after_integer_separately() {
        assert_eq!(
            kinds("1..3")[..4],
            [Kind::Number, Kind::Dot, Kind::Dot, Kind::Number]
        );
        assert_eq!(
            kinds("2.pow(k)")[..3],
            [Kind::Number, Kind::Dot, Kind::Ident]
        );
        assert_eq!(kinds("1.5e3")[0], Kind::Decimal);
        assert_eq!(kinds("1e-4")[..2], [Kind::Decimal, Kind::Eof]);
        assert_eq!(kinds("2E10")[..2], [Kind::Decimal, Kind::Eof]);
        assert_eq!(kinds("1e")[0], Kind::MissingExponentDigits);
        assert_eq!(kinds("1e+")[0], Kind::MissingExponentDigits);
        assert_eq!(kinds("1ex")[0], Kind::MissingExponentDigits);
        assert_eq!(kinds("1.e5")[..3], [Kind::Number, Kind::Dot, Kind::Ident]);
        assert_eq!(kinds("x.e5")[..3], [Kind::Ident, Kind::Dot, Kind::Ident]);
        assert_eq!(kinds("0x1e5")[..2], [Kind::Number, Kind::Eof]);
        assert_eq!(kinds("0xffTrue")[0], Kind::Error);
        assert_eq!(kinds("0x")[0], Kind::Error);
        assert_eq!(kinds("0b2")[..2], [Kind::Error, Kind::Eof]);
    }

    #[test]
    fn skips_a_byte_order_mark_at_the_start() {
        let source = "\u{feff}x = 1";
        let tokens = lex(source).unwrap();
        assert_eq!(tokens[0].text(source), "x");
        assert!(tokens[0].begins_line(source));
        assert_eq!(kinds(source)[..2], [Kind::Ident, Kind::Eq]);
        assert_eq!(kinds("x\u{feff} = 1")[1], Kind::Error);
        assert_eq!(kinds("\u{feff}\u{feff}x")[0], Kind::Error);
    }

    #[test]
    fn lexes_character_escapes() {
        assert_eq!(kinds(r"'\u{e9}'"), [Kind::Char, Kind::Eof]);
        assert_eq!(
            kinds(r"'\u{80}'..'\u{ff}'"),
            [Kind::Char, Kind::Dot, Kind::Dot, Kind::Char, Kind::Eof]
        );
        assert_eq!(kinds(r"'\n'"), [Kind::Char, Kind::Eof]);
        assert_eq!(kinds(r"'\u{}'")[0], Kind::Error);
    }

    #[test]
    fn no_token_marks_a_line_end() {
        use Kind::{Arrow, Dot, Ident, LParen, Minus, RParen, TypeIdent};
        assert_eq!(kinds("a\nb"), [Ident, Ident, Kind::Eof]);
        assert_eq!(kinds("a ->\nb"), [Ident, Arrow, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n  .b"), [Ident, Dot, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n-b"), [Ident, Minus, Ident, Kind::Eof]);
        assert_eq!(
            kinds("T.(a\nb\n)"),
            [TypeIdent, Dot, LParen, Ident, Ident, RParen, Kind::Eof]
        );
        assert_eq!(kinds("a\n"), [Ident, Kind::Eof]);
    }

    #[test]
    fn a_call_touches_what_it_calls() {
        use Kind::{CallParen, LParen};
        for (source, at, kind) in [
            ("f(a)", 1, CallParen),
            ("f!(a)", 1, CallParen),
            ("List(a)", 1, CallParen),
            ("f(a)(b)", 4, CallParen),
            ("f(\n(a))", 2, LParen),
            ("f (a)", 1, LParen),
            ("f! (a)", 1, LParen),
            ("f\n(a)", 1, LParen),
            ("f # note\n\n  (a)", 1, LParen),
            ("[f\n(a)]", 2, LParen),
            ("a *(b)", 2, LParen),
            ("x =(y)", 2, LParen),
            ("\"${f(a)}\"", 3, CallParen),
            ("\"${f (a)}\"", 3, LParen),
        ] {
            assert_eq!(kinds(source)[at], kind, "{source}");
        }
    }

    #[test]
    fn lexes_operators_whatever_the_space() {
        use Kind::{Bang, Bar, EqEq, Minus, Star};
        for (source, at, kind) in [
            ("a - b", 1, Minus),
            ("a-b", 1, Minus),
            ("a- b", 1, Minus),
            ("a -b", 1, Minus),
            ("x = - b", 2, Minus),
            ("[-4, -5]", 1, Minus),
            ("!ready", 0, Bang),
            ("! ready", 0, Bang),
            ("a -\n  b", 1, Minus),
            ("a\n  - b", 1, Minus),
            ("a * b", 1, Star),
            ("[a, *rest]", 3, Star),
            ("[a, * rest]", 3, Star),
            ("a *b", 1, Star),
            ("{x, *}", 3, Star),
            ("a == b", 1, EqEq),
            ("a==b", 1, EqEq),
            ("[a, ==b]", 3, EqEq),
            ("[a, == b]", 3, EqEq),
            ("a | b", 1, Bar),
            ("f(a, |x| x)", 4, Bar),
        ] {
            assert_eq!(kinds(source)[at], kind, "{source}");
        }
    }

    #[test]
    fn lexes_effect_names_and_identifiers() {
        assert_eq!(kinds("f!")[0], Kind::EffectIdent);
        assert_eq!(kinds("a!=b")[..3], [Kind::Ident, Kind::Ne, Kind::Ident]);
        assert_eq!(kinds("_")[0], Kind::Wild);
        assert_eq!(kinds("_x")[0], Kind::Ident);
        assert_eq!(kinds("iffy")[0], Kind::Ident);
        assert_eq!(kinds("if")[0], Kind::KwIf);
    }

    #[test]
    fn shifts_are_two_angles_touching() {
        use Kind::{Arrow, Ge, Gt, Ident, Le, Lt, Minus, Number, Shl, Shr};
        for (source, expected) in [
            ("a << b", &[Ident, Shl, Ident][..]),
            ("a>>b", &[Ident, Shr, Ident]),
            ("a < < b", &[Ident, Lt, Lt, Ident]),
            ("a > > b", &[Ident, Gt, Gt, Ident]),
            ("a <<= b", &[Ident, Shl, Kind::Eq, Ident]),
            ("a <= b", &[Ident, Le, Ident]),
            ("a >= b", &[Ident, Ge, Ident]),
            ("a < b", &[Ident, Lt, Ident]),
            ("a<-1", &[Ident, Lt, Minus, Number]),
            ("a < -1", &[Ident, Lt, Minus, Number]),
            ("a -> b", &[Ident, Arrow, Ident]),
            ("a ->> b", &[Ident, Arrow, Gt, Ident]),
            ("a <<\n  b", &[Ident, Shl, Ident]),
            ("a >>\n  b", &[Ident, Shr, Ident]),
        ] {
            let mut expected = expected.to_vec();
            expected.push(Kind::Eof);
            assert_eq!(kinds(source), expected, "{source}");
        }
        let aligned = ["\"${x:", "<5}${y:", ">3}\""].concat();
        assert_eq!(
            kinds(&aligned)[..9],
            [
                Kind::StrStart,
                Kind::InterpolationStart,
                Ident,
                Kind::Colon,
                Lt,
                Number,
                Kind::InterpolationEnd,
                Kind::InterpolationStart,
                Ident
            ]
        );
    }
}
