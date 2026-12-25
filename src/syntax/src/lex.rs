//! The lexer: source text to tokens.
//!
//! Elements are separated by commas, and space only separates tokens. A line
//! break is a space like any other, and so is a comment, from `#` to the end
//! of the line: the parser ends a line where the next token cannot continue
//! it. What touches a name is part of it, the `(` of a call as an effect's
//! `!`. `Context` lists every decision made here from a token's
//! surroundings, so the grammar reads kinds alone.

// Token recognition is clearer as one exhaustive byte match than as
// forwarding helpers cut to satisfy a line-count heuristic.
#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use super::ast::Span;
use faun_diagnostics::syntax::tokens::source_too_large;

listed! {
    /// What the lexer decides from a token's surroundings, which the grammar
    /// therefore never states. [`Lexer::holds`] has the condition of each.
    enum Context {
        /// `(` touching the operand before it opens a call's arguments, or a
        /// type's.
        Call,
        /// `!` touching a lowercase name is part of the name, unless it
        /// begins `!=`.
        EffectMark,
        /// Inside a string's `${`, tokens are ordinary up to the next `}`, and
        /// a `"`, a `{` or a `#` is an error, so a string never nests.
        Interpolation,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A word that begins with a lowercase letter or `_`.
    Ident,
    /// A term name with its `!`.
    EffectIdent,
    /// A capitalised word.
    TypeIdent,
    /// The wildcard `_` alone.
    Wild,
    /// `12`, `0xff`, `0b101`.
    Number,
    /// `1.5`, `2.0e3`: digits on both sides of a point.
    Decimal,
    Char,
    StrStart,
    /// A run of text inside a string, with its escapes still written.
    StrText,
    /// `${` inside a string; ordinary tokens follow up to the next `}`.
    InterpolationStart,
    InterpolationEnd,
    StrEnd,
    LParen,
    /// `(` touching an operand: a call's arguments, or a type's.
    CallParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    /// `.`: a member, a section, a builder's record, a range, a method
    /// block or every constructor, which the token after it tells apart.
    Dot,
    Colon,
    Arrow,
    FatArrow,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Shl,
    Shr,
    Plus,
    /// `-`: a subtraction, or a negation.
    Minus,
    /// `*`: a multiplication, or a rest.
    Star,
    Slash,
    Percent,
    Amp,
    /// `|`: an or, or a lambda's parameters.
    Bar,
    Caret,
    Comma,
    Bang,
    Question,
    KwIf,
    KwThen,
    KwElse,
    KwIs,
    KwReturn,
    KwPackage,
    KwImport,
    KwExport,
    KwWhere,
    KwExpect,
    /// A character no token starts with, or a literal left unfinished.
    Error,
    /// A decimal's exponent marker and optional sign without digits.
    MissingExponentDigits,
    /// A `"`, a `{`, a `#`, or a character that writes a quote or a brace,
    /// inside an interpolation: an error.
    Nested,
    /// The end of the text; every token stream ends with one.
    Eof,
}

impl Kind {
    pub(crate) const fn is_name(self) -> bool {
        matches!(self, Self::Ident | Self::EffectIdent | Self::TypeIdent)
    }

    pub(crate) const fn begins_expression(self) -> bool {
        matches!(
            self,
            Self::Minus
                | Self::Bang
                | Self::EqEq
                | Self::Number
                | Self::Char
                | Self::Decimal
                | Self::Wild
                | Self::StrStart
                | Self::LBracket
                | Self::LBrace
                | Self::LParen
                | Self::TypeIdent
                | Self::Ident
                | Self::EffectIdent
                | Self::KwIf
        )
    }

    pub(crate) const fn begins_type(self) -> bool {
        matches!(
            self,
            Self::TypeIdent
                | Self::Ident
                | Self::Wild
                | Self::LParen
                | Self::LBracket
                | Self::LBrace
        )
    }

    pub(crate) const fn begins_item(self) -> bool {
        matches!(
            self,
            Self::Ident
                | Self::EffectIdent
                | Self::TypeIdent
                | Self::KwPackage
                | Self::KwImport
                | Self::KwExport
                | Self::KwExpect
                | Self::LParen
        )
    }

    pub(crate) const fn is_opening(self) -> bool {
        matches!(
            self,
            Self::LParen | Self::CallParen | Self::LBracket | Self::LBrace
        )
    }

    pub(crate) const fn is_closing(self) -> bool {
        matches!(self, Self::RParen | Self::RBracket | Self::RBrace)
    }

    pub(crate) const fn ends_operand(self) -> bool {
        matches!(
            self,
            Self::Ident
                | Self::EffectIdent
                | Self::TypeIdent
                | Self::Wild
                | Self::Number
                | Self::Decimal
                | Self::Char
                | Self::StrEnd
                | Self::RParen
                | Self::RBracket
                | Self::RBrace
                | Self::Question
                | Self::Error
                | Self::MissingExponentDigits
                | Self::Nested
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
}

impl Token {
    #[must_use]
    pub const fn span(self) -> Span {
        Span {
            start: self.start,
            end: self.end,
        }
    }

    #[must_use]
    pub fn text(self, src: &str) -> &str {
        self.span().text(src)
    }

    /// Whether only space stands before this token on its line.
    pub(crate) fn begins_line(self, src: &str) -> bool {
        let before = &src[..usize::try_from(self.start).expect("u32 fits usize")];
        before
            .trim_start_matches(BYTE_ORDER_MARK)
            .bytes()
            .rev()
            .take_while(|&byte| byte != b'\n')
            .all(|byte| matches!(byte, b' ' | b'\t' | b'\r'))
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

pub use faun_diagnostics::BYTE_ORDER_MARK;

/// Splits source text into tokens, an invalid character into [`Kind::Error`].
///
/// # Errors
///
/// Rejects a source whose byte offsets cannot fit in a token.
pub fn lex(src: &str) -> Result<Vec<Token>, SourceTooLarge> {
    if u32::try_from(src.len()).is_err() {
        return Err(SourceTooLarge);
    }
    Ok(Lexer {
        src,
        bytes: src.as_bytes(),
        at: if src.starts_with(BYTE_ORDER_MARK) {
            BYTE_ORDER_MARK.len_utf8()
        } else {
            0
        },
        // A token is two bytes or more in all but the densest text.
        out: Vec::with_capacity(src.len() / 2 + 1),
        in_interpolation: false,
    }
    .run())
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    at: usize,
    out: Vec<Token>,
    in_interpolation: bool,
}

impl Lexer<'_> {
    fn run(mut self) -> Vec<Token> {
        loop {
            self.skip_space();
            let start = self.at;
            let Some(&byte) = self.bytes.get(self.at) else {
                self.push(Kind::Eof, start);
                return self.out;
            };
            match byte {
                b'"' | b'{' | b'#' if self.in_interpolation => {
                    self.at += 1;
                    self.push(Kind::Nested, start);
                    if byte == b'"' {
                        self.abandon_string();
                    }
                }
                b'"' => {
                    self.at += 1;
                    self.push(Kind::StrStart, start);
                    self.string();
                }
                b'\'' => {
                    let kind = self.char_literal();
                    let nests = self.in_interpolation
                        && self.bytes[start..self.at]
                            .iter()
                            .any(|byte| b"\"{}".contains(byte));
                    self.push(if nests { Kind::Nested } else { kind }, start);
                }
                b'0'..=b'9' => {
                    let kind = self.number();
                    self.push(kind, start);
                }
                b'a'..=b'z' | b'_' => {
                    let kind = self.word();
                    self.push(kind, start);
                }
                b'A'..=b'Z' => {
                    self.at += 1;
                    self.eat_word_chars();
                    self.push(Kind::TypeIdent, start);
                }
                b'}' => {
                    self.at += 1;
                    if self.holds(Context::Interpolation) {
                        self.push(Kind::InterpolationEnd, start);
                        self.in_interpolation = false;
                        self.string();
                    } else {
                        self.push(Kind::RBrace, start);
                    }
                }
                b'{' => {
                    self.at += 1;
                    self.push(Kind::LBrace, start);
                }
                _ => self.punctuation(start),
            }
        }
    }

    /// Where the inner string ends cannot be known, so the rest of the line
    /// is skipped and the next line is read as code.
    fn abandon_string(&mut self) {
        self.in_interpolation = false;
        while self
            .bytes
            .get(self.at)
            .is_some_and(|byte| !matches!(byte, b'\n' | b'\r'))
        {
            self.at += 1;
        }
    }

    fn push(&mut self, kind: Kind, start: usize) {
        self.out.push(Token {
            kind,
            start: offset(start),
            end: offset(self.at),
        });
    }

    /// Whether `rule` holds for the character at `at`. Every decision made
    /// from what surrounds a token is an arm here.
    #[inline]
    fn holds(&self, rule: Context) -> bool {
        match rule {
            Context::Call => self
                .out
                .last()
                .is_some_and(|last| last.end == offset(self.at) && last.kind.ends_operand()),
            Context::EffectMark => {
                self.bytes.get(self.at) == Some(&b'!') && self.bytes.get(self.at + 1) != Some(&b'=')
            }
            Context::Interpolation => self.in_interpolation,
        }
    }

    fn skip_space(&mut self) {
        while let Some(&byte) = self.bytes.get(self.at) {
            match byte {
                b' ' | b'\t' | b'\n' | b'\r' => self.at += 1,
                b'#' if self.in_interpolation => return,
                b'#' => {
                    while let Some(&byte) = self.bytes.get(self.at)
                        && byte != b'\n'
                        && byte != b'\r'
                    {
                        self.at += 1;
                    }
                }
                _ => return,
            }
        }
    }

    fn string(&mut self) {
        let start = self.at;
        while let Some(&byte) = self.bytes.get(self.at) {
            match byte {
                b'"' => break,
                b'$' if self.bytes.get(self.at + 1) == Some(&b'{') => break,
                b'\\' => {
                    self.at += 1;
                    if let Some(c) = self.src[self.at..].chars().next() {
                        self.at += c.len_utf8();
                    }
                }
                _ => self.at += 1,
            }
        }
        if self.at > start {
            self.push(Kind::StrText, start);
        }
        let start = self.at;
        match self.bytes.get(self.at) {
            Some(b'"') => {
                self.at += 1;
                self.push(Kind::StrEnd, start);
            }
            Some(b'$') => {
                self.at += 2;
                self.push(Kind::InterpolationStart, start);
                self.in_interpolation = true;
            }
            _ => {
                // The parser reports where the unterminated string began.
                self.push(Kind::Error, start);
            }
        }
    }

    fn char_literal(&mut self) -> Kind {
        let start = self.at;
        self.at += 1;
        match self.bytes.get(self.at) {
            Some(b'\\') => {
                self.at += 1;
                // Any escape other than `\u{...}` is one character, which
                // decoding checks.
                if let Some(end) = self.unicode_escape_end() {
                    self.at = end;
                } else {
                    match self.src[self.at..].chars().next() {
                        Some(c) => self.at += c.len_utf8(),
                        None => return Kind::Error,
                    }
                }
            }
            Some(b'\'' | b'\n' | b'\r') | None => {
                self.at = start + 1;
                return Kind::Error;
            }
            Some(_) => {
                let c = self.src[self.at..].chars().next().expect("a character");
                self.at += c.len_utf8();
            }
        }
        if self.bytes.get(self.at) == Some(&b'\'') {
            self.at += 1;
            Kind::Char
        } else {
            Kind::Error
        }
    }

    /// Returns where a `u{...}` escape ends, if one is next.
    fn unicode_escape_end(&self) -> Option<usize> {
        let rest = self.bytes.get(self.at..)?;
        let digits = rest.strip_prefix(b"u{")?;
        let count = digits
            .iter()
            .take_while(|byte| byte.is_ascii_hexdigit())
            .count();
        if count == 0 || digits.get(count) != Some(&b'}') {
            return None;
        }
        Some(self.at + 2 + count + 1)
    }

    fn number(&mut self) -> Kind {
        let radix = match (self.bytes.get(self.at), self.bytes.get(self.at + 1)) {
            (Some(b'0'), Some(b'x')) => Some(16),
            (Some(b'0'), Some(b'b')) => Some(2),
            _ => None,
        };
        let mut kind = Kind::Number;
        if let Some(radix) = radix {
            self.at += 2;
            let digits = self.at;
            while self
                .bytes
                .get(self.at)
                .is_some_and(|byte| char::from(*byte).is_digit(radix))
            {
                self.at += 1;
            }
            if self.at == digits {
                self.eat_word_chars();
                return Kind::Error;
            }
        } else {
            self.eat_digits();
            // Only a point with digits after it belongs to a decimal, so
            // `2.pow(k)` and `1..3` keep their points for the grammar.
            if self.bytes.get(self.at) == Some(&b'.')
                && self.bytes.get(self.at + 1).is_some_and(u8::is_ascii_digit)
            {
                self.at += 1;
                self.eat_digits();
                kind = Kind::Decimal;
            }
            // An exponent makes a decimal, point or no point: `1e-4`.
            if matches!(self.bytes.get(self.at), Some(b'e' | b'E')) {
                self.at += 1;
                if matches!(self.bytes.get(self.at), Some(b'+' | b'-')) {
                    self.at += 1;
                }
                if !self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                    return Kind::MissingExponentDigits;
                }
                self.eat_digits();
                kind = Kind::Decimal;
            }
        }
        // A numeral ends where a word would: `1True` is no token at all.
        if self
            .bytes
            .get(self.at)
            .is_some_and(|byte| is_word_char(*byte))
        {
            self.eat_word_chars();
            return Kind::Error;
        }
        kind
    }

    fn eat_digits(&mut self) {
        while self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
            self.at += 1;
        }
    }

    fn eat_word_chars(&mut self) {
        while self
            .bytes
            .get(self.at)
            .is_some_and(|byte| is_word_char(*byte))
        {
            self.at += 1;
        }
    }

    fn word(&mut self) -> Kind {
        let start = self.at;
        self.at += 1;
        self.eat_word_chars();
        let kind = match &self.bytes[start..self.at] {
            b"_" => return Kind::Wild,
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
            _ => Kind::Ident,
        };
        if kind != Kind::Ident {
            return kind;
        }
        if self.holds(Context::EffectMark) {
            self.at += 1;
            return Kind::EffectIdent;
        }
        Kind::Ident
    }

    fn punctuation(&mut self, start: usize) {
        let next = self.bytes.get(self.at + 1).copied();
        let two = |lexer: &mut Self, kind: Kind| {
            lexer.at += 2;
            lexer.push(kind, start);
        };
        let one = |lexer: &mut Self, kind: Kind| {
            lexer.at += 1;
            lexer.push(kind, start);
        };
        match self.bytes[self.at] {
            b'-' if next == Some(b'>') => two(self, Kind::Arrow),
            b'-' => one(self, Kind::Minus),
            b'.' => one(self, Kind::Dot),
            b'=' if next == Some(b'=') => two(self, Kind::EqEq),
            b'=' if next == Some(b'>') => two(self, Kind::FatArrow),
            b'=' => one(self, Kind::Eq),
            b'!' if next == Some(b'=') => two(self, Kind::Ne),
            b'!' => one(self, Kind::Bang),
            b'<' if next == Some(b'=') => two(self, Kind::Le),
            b'<' if next == Some(b'<') => two(self, Kind::Shl),
            b'<' => one(self, Kind::Lt),
            b'>' if next == Some(b'=') => two(self, Kind::Ge),
            b'>' if next == Some(b'>') => two(self, Kind::Shr),
            b'>' => one(self, Kind::Gt),
            b'+' => one(self, Kind::Plus),
            b'*' => one(self, Kind::Star),
            b'/' => one(self, Kind::Slash),
            b'%' => one(self, Kind::Percent),
            b'&' => one(self, Kind::Amp),
            b'|' => one(self, Kind::Bar),
            b'^' => one(self, Kind::Caret),
            b'?' => one(self, Kind::Question),
            b',' => one(self, Kind::Comma),
            b':' => one(self, Kind::Colon),
            b'(' if self.holds(Context::Call) => one(self, Kind::CallParen),
            b'(' => one(self, Kind::LParen),
            b')' => one(self, Kind::RParen),
            b'[' => one(self, Kind::LBracket),
            b']' => one(self, Kind::RBracket),
            _ => {
                let c = self.src[self.at..].chars().next().expect("a character");
                self.at += c.len_utf8();
                self.push(Kind::Error, start);
            }
        }
    }
}

/// Returns the comments in `source`, each from its `#` to the end of its line.
///
/// A comment is space to the parser, so it is never a token.
///
/// # Panics
///
/// Panics if [`lex`] did not build `tokens` from `source`.
pub fn comments<'a>(source: &'a str, tokens: &'a [Token]) -> impl Iterator<Item = Span> + 'a {
    let ends = std::iter::once(0).chain(tokens.iter().map(|token| token.end));
    let gaps = ends.zip(tokens.iter().map(|token| token.start));
    gaps.flat_map(move |(from, to)| {
        let gap = Span {
            start: from,
            end: to,
        }
        .text(source);
        let mut at = 0;
        std::iter::from_fn(move || {
            let hash = at + gap[at..].find('#')?;
            let end = gap[hash..]
                .find(['\n', '\r'])
                .map_or(gap.len(), |length| hash + length);
            at = end;
            Some(Span::new(
                usize::try_from(from).expect("u32 fits usize") + hash,
                usize::try_from(from).expect("u32 fits usize") + end,
            ))
        })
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

fn is_word_char(byte: u8) -> bool {
    WORD[usize::from(byte)]
}

static WORD: [bool; 256] = {
    let mut word = [false; 256];
    let mut byte = 0;
    while byte < word.len() {
        // `0`–`9`, `A`–`Z`, `_` and `a`–`z`.
        word[byte] = matches!(byte, 48..=57 | 65..=90 | 95 | 97..=122);
        byte += 1;
    }
    word
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::INVARIANT;

    fn kinds(src: &str) -> Vec<Kind> {
        lex(src).unwrap().into_iter().map(|t| t.kind).collect()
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
        assert_eq!(kinds(r#""${'#'}""#)[2], Kind::Char);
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
        assert_eq!(
            kinds(r#""\"\${""#),
            [Kind::StrStart, Kind::StrText, Kind::StrEnd, Kind::Eof]
        );
    }

    /// A whole string, its interpolations included: text that is no quote, backslash
    /// or dollar, an escape, a dollar that opens no interpolation, and an interpolation up
    /// to its first `}`. An engine with look-ahead may write it
    /// `"(?:[^"\\$]|\\.|\$(?!\{)|\$\{[^"{}]*\})*"`.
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
