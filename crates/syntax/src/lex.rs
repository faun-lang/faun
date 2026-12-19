//! The lexer: source text to tokens.
//!
//! Elements are separated by commas, so space only separates words and
//! decides what binds by adjacency. The grammar never sees a space, and a
//! comment, from `#` to the end of the line, counts as space. A line of
//! items or of a block ends with a [`Kind::Newline`] where a line break
//! falls between a token that can end a line and one that can begin a line,
//! outside every bracket but a method block's `.(` and a plain `(`.
//! Adjacency is decided here, so the grammar reads kinds alone, and space
//! never chooses between two readings: each spelling has one, or none.
//! `Context` lists every such decision.

// Token recognition is clearer as one exhaustive byte match than as
// forwarding helpers cut to satisfy a line-count heuristic.
#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use super::ast::Span;

listed! {
    /// What the lexer decides from a token's surroundings, which the grammar
    /// therefore never states. [`Lexer::holds`] has the condition of each.
    enum Context {
        /// `(` touching an operand opens a call's arguments, or a type's.
        Call,
        /// `.` touching a member after a call's `(` or a `,` begins a section.
        Section,
        /// `.`, `..`, `.*` and `?` touch what they join.
        Joined,
        /// A prefix `-` or `!`, a rest's `*` and a pattern's `==` touch what
        /// they take, and an infix one is spaced alike on both sides.
        Spacing,
        /// `!` touching a lowercase name is part of the name, unless it
        /// begins `!=`.
        EffectMark,
        /// A line break ends a line between a token that can end one and a
        /// token that can begin one, outside a splice and every bracket but
        /// `.(` and a plain `(`.
        LineEnd,
        /// A line beginning `if` continues the line before where items are
        /// written, or where that line has an `if` with no `else` or `return`.
        LeadingIf,
        /// Inside a string's `${`, tokens are ordinary up to the next `}`, and
        /// a `"`, a `{` or a `#` is an error, so a string never nests.
        Splice,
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
    SpliceStart,
    SpliceEnd,
    StrEnd,
    LParen,
    /// `(` straight after an operand: a call's arguments, or a type's.
    CallParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    /// `.(`, opening a method block.
    DotParen,
    /// `.*`, every constructor of a type.
    DotStar,
    DotDot,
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
    /// `.`, `..`, `.*` or `?` with space where it joins: an error.
    Detached,
    /// A prefix `-`, `!` or rest's `*` apart from its operand, or a `-` or
    /// `*` that touches what follows it but is apart from the value before
    /// it: an error.
    Apart,
    /// A `"`, a `{`, a `#`, or a character that writes a quote or a brace,
    /// inside a splice: an error.
    Nested,
    /// The end of a line of items or of a body; see the module header.
    Newline,
    /// The end of the text; every token stream ends with one.
    Eof,
}

impl Kind {
    pub(crate) const fn is_opening(self) -> bool {
        matches!(
            self,
            Self::LParen | Self::CallParen | Self::LBracket | Self::LBrace | Self::DotParen
        )
    }

    pub(crate) const fn is_closing(self) -> bool {
        matches!(self, Self::RParen | Self::RBracket | Self::RBrace)
    }

    pub(crate) const fn can_end_line(self) -> bool {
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
                | Self::DotStar
                | Self::Question
                | Self::Error
                | Self::MissingExponentDigits
                | Self::Nested
        )
    }

    /// A line beginning with one of these continues the one before, because
    /// no line begins with it, and a closing bracket ends the line inside it,
    /// so a block's `)` may sit on its own line. An infix operator is not
    /// one: a line continues only past an operator at its end, so `-b` or
    /// `|x| …` beginning a line begins an expression.
    const fn can_continue_line(self) -> bool {
        matches!(
            self,
            Self::RParen
                | Self::RBracket
                | Self::RBrace
                | Self::Dot
                | Self::DotParen
                | Self::DotStar
                | Self::DotDot
                | Self::Question
                | Self::Colon
                | Self::Arrow
                | Self::FatArrow
                | Self::Eq
                | Self::KwWhere
                | Self::KwThen
                | Self::KwElse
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
    /// Returns this token's byte range.
    ///
    /// # Panics
    ///
    /// Panics only on a target whose address space cannot represent a `u32`.
    #[must_use]
    pub fn span(self) -> Span {
        let start = usize::try_from(self.start).expect("u32 fits usize");
        let end = usize::try_from(self.end).expect("u32 fits usize");
        Span::new(start, end)
    }

    #[must_use]
    pub fn text(self, src: &str) -> &str {
        self.span().text(src)
    }
}

/// Lines end inside a method block, which contains items as the top level
/// does, and inside a plain `(`, which may contain a block's lines, but not
/// inside any other bracket.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bracket {
    Items,
    Lines(Choice),
    Joined,
}

/// Whether the line being read has an `if` with neither an `else` nor a
/// `return` after it yet.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Choice {
    Unfinished,
    Finished,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTooLarge;

impl std::fmt::Display for SourceTooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("this file contains 4 GiB or more")
    }
}

impl std::error::Error for SourceTooLarge {}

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
        at: 0,
        // A token is two bytes or more in all but the densest text.
        out: Vec::with_capacity(src.len() / 2 + 1),
        in_splice: false,
        brackets: Vec::new(),
        space_before: false,
        newline_before: false,
        last: None,
    }
    .run())
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    at: usize,
    out: Vec<Token>,
    in_splice: bool,
    brackets: Vec<Bracket>,
    space_before: bool,
    newline_before: bool,
    /// This includes a pushed `Newline`.
    last: Option<Kind>,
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
                b'"' | b'{' | b'#' if self.in_splice => {
                    self.at += 1;
                    self.plain(Kind::Nested, start);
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
                    let nests = self.in_splice
                        && self.bytes[start..self.at]
                            .iter()
                            .any(|byte| b"\"{}".contains(byte));
                    self.plain(if nests { Kind::Nested } else { kind }, start);
                }
                b'0'..=b'9' => {
                    let kind = self.number();
                    self.plain(kind, start);
                }
                b'a'..=b'z' | b'_' => {
                    let kind = self.word();
                    self.plain(kind, start);
                    match kind {
                        Kind::KwIf => self.set_choice(Choice::Unfinished),
                        Kind::KwElse | Kind::KwReturn => self.set_choice(Choice::Finished),
                        _ => {}
                    }
                }
                b'A'..=b'Z' => {
                    self.at += 1;
                    self.eat_word_chars();
                    self.plain(Kind::TypeIdent, start);
                }
                b'}' => {
                    self.at += 1;
                    if self.holds(Context::Splice, Kind::RBrace) {
                        self.push(Kind::SpliceEnd, start);
                        self.in_splice = false;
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

    /// Only for a token that is no bracket and whose kind does not depend on
    /// what it touches.
    fn plain(&mut self, kind: Kind, start: usize) {
        self.break_line(kind);
        self.put(kind, start);
    }

    /// Each caller names its kind, so inlining drops the work that does not
    /// concern that kind.
    #[expect(
        clippy::inline_always,
        reason = "inlined where its kind is known, it is only that kind's work"
    )]
    #[inline(always)]
    fn push(&mut self, kind: Kind, start: usize) {
        self.break_line(kind);
        let kind = match kind {
            Kind::LParen
            | Kind::Dot
            | Kind::DotDot
            | Kind::DotStar
            | Kind::Question
            | Kind::Minus
            | Kind::Star
            | Kind::EqEq
            | Kind::Bang => self.classify(kind),
            kind => kind,
        };
        match kind {
            // No line ends in a splice, so its brackets are not kept, and
            // one left open by an error cannot join the lines after it.
            _ if self.in_splice => {}
            // A plain `(` may contain a block's lines, where a call's cannot.
            Kind::DotParen => self.brackets.push(Bracket::Items),
            Kind::LParen => self.brackets.push(Bracket::Lines(Choice::Finished)),
            Kind::CallParen | Kind::LBracket | Kind::LBrace => {
                self.brackets.push(Bracket::Joined);
            }
            Kind::RParen | Kind::RBracket | Kind::RBrace => {
                self.brackets.pop();
            }
            _ => {}
        }
        self.put(kind, start);
    }

    /// Where the inner string ends cannot be known, so the rest of the line
    /// is skipped and the next line is read as code.
    fn abandon_string(&mut self) {
        self.in_splice = false;
        while self
            .bytes
            .get(self.at)
            .is_some_and(|byte| !matches!(byte, b'\n' | b'\r'))
        {
            self.at += 1;
        }
    }

    fn set_choice(&mut self, choice: Choice) {
        if self.in_splice {
            return;
        }
        if let Some(Bracket::Lines(current)) = self.brackets.last_mut() {
            *current = choice;
        }
    }

    fn break_line(&mut self, kind: Kind) {
        if self.newline_before && self.is_line_end_before(kind) {
            let at = self.out.last().expect("a token before a line break").end;
            self.out.push(Token {
                kind: Kind::Newline,
                start: at,
                end: at,
            });
            self.last = Some(Kind::Newline);
            self.set_choice(Choice::Finished);
        }
    }

    fn put(&mut self, kind: Kind, start: usize) {
        self.out.push(Token {
            kind,
            start: offset(start),
            end: offset(self.at),
        });
        self.last = Some(kind);
        self.space_before = false;
        self.newline_before = false;
    }

    fn classify(&self, kind: Kind) -> Kind {
        match kind {
            Kind::LParen if self.holds(Context::Call, kind) => Kind::CallParen,
            Kind::Dot if self.holds(Context::Section, kind) => Kind::Dot,
            Kind::Dot | Kind::DotDot | Kind::DotStar | Kind::Question
                if !self.holds(Context::Joined, kind) =>
            {
                Kind::Detached
            }
            Kind::Minus | Kind::Bang | Kind::Star | Kind::EqEq
                if !self.holds(Context::Spacing, kind) =>
            {
                Kind::Apart
            }
            kind => kind,
        }
    }

    /// Whether `rule` holds for the token of `kind` being read. Every decision
    /// made from what surrounds a token is an arm here.
    #[inline]
    fn holds(&self, rule: Context, kind: Kind) -> bool {
        let operand = || self.last.is_some_and(Kind::can_end_line);
        let before = self.space_before;
        let bracket = self.brackets.last().copied();
        let items = bracket.is_none_or(|bracket| bracket == Bracket::Items);
        match rule {
            Context::Call => operand() && !before,
            Context::Section => {
                !self.space_after() && matches!(self.last, Some(Kind::CallParen | Kind::Comma))
            }
            Context::Joined => match kind {
                Kind::Dot => !(before && !self.newline_before || self.space_after()),
                Kind::DotDot => !(before || self.space_after()),
                _ => !before,
            },
            Context::Spacing => {
                if operand() {
                    kind == Kind::Bang || !before || self.space_after()
                } else {
                    !self.space_after()
                }
            }
            Context::EffectMark => {
                self.bytes.get(self.at) == Some(&b'!') && self.bytes.get(self.at + 1) != Some(&b'=')
            }
            Context::LineEnd => {
                !self.in_splice
                    && (items || matches!(bracket, Some(Bracket::Lines(_))))
                    && kind != Kind::Eof
                    && operand()
                    && !kind.can_continue_line()
            }
            Context::LeadingIf => items || bracket == Some(Bracket::Lines(Choice::Unfinished)),
            Context::Splice => self.in_splice,
        }
    }

    fn space_after(&self) -> bool {
        self.bytes
            .get(self.at)
            .is_none_or(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r' | b'#'))
    }

    /// A line beginning `if` continues a guard or an unfinished choice, so
    /// the parser never looks past a line end to find a choice's next
    /// condition. An `if … return …` line is whole.
    fn is_line_end_before(&self, kind: Kind) -> bool {
        self.holds(Context::LineEnd, kind)
            && !(kind == Kind::KwIf && self.holds(Context::LeadingIf, kind))
    }

    fn skip_space(&mut self) {
        while let Some(&byte) = self.bytes.get(self.at) {
            match byte {
                b' ' | b'\t' => self.at += 1,
                b'\n' | b'\r' => {
                    self.newline_before = true;
                    self.at += 1;
                }
                b'#' if self.in_splice => return,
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
            self.space_before = true;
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
                self.push(Kind::SpliceStart, start);
                self.in_splice = true;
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

    /// Reads a `u{...}` escape as the tree-sitter grammar does.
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
        if self.holds(Context::EffectMark, kind) {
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
            b'.' if next == Some(b'.') => two(self, Kind::DotDot),
            b'.' if next == Some(b'(') => two(self, Kind::DotParen),
            b'.' if next == Some(b'*') => two(self, Kind::DotStar),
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
            b'(' => one(self, Kind::LParen),
            b')' => one(self, Kind::RParen),
            b'[' => one(self, Kind::LBracket),
            b']' => one(self, Kind::RBracket),
            _ => {
                let c = self.src[self.at..].chars().next().expect("a character");
                self.at += c.len_utf8();
                self.plain(Kind::Error, start);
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
    fn context_rules_are_the_listed_eight() {
        let names: Vec<String> = Context::ALL
            .iter()
            .map(|rule| format!("{rule:?}"))
            .collect();
        assert_eq!(
            names,
            [
                "Call",
                "Section",
                "Joined",
                "Spacing",
                "EffectMark",
                "LineEnd",
                "LeadingIf",
                "Splice"
            ],
            "{INVARIANT}"
        );
    }

    #[test]
    fn lexes_call_paren_only_when_touching() {
        assert_eq!(kinds("f(x)")[1], Kind::CallParen);
        assert_eq!(kinds("f (x)")[1], Kind::LParen);
        assert_eq!(kinds("f(a, b)")[3], Kind::Comma);
        assert_eq!(kinds("x .y")[1], Kind::Detached);
        assert_eq!(kinds("x\n  .y")[1], Kind::Dot);
    }

    #[test]
    fn lexes_section_dot_at_argument_start() {
        assert_eq!(kinds("f(.y)")[2], Kind::Dot);
        assert_eq!(kinds("f(a, .y)")[4], Kind::Dot);
        assert_eq!(kinds("f(a,\n  .y)")[4], Kind::Dot);
        assert_eq!(kinds("f(. y)")[2], Kind::Detached);
        assert_eq!(kinds("x = .y")[2], Kind::Detached);
        assert_eq!(kinds("f(a | .y)")[4], Kind::Detached);
    }

    #[test]
    fn strings_splice_ordinary_tokens() {
        assert_eq!(
            kinds(r#""a${x}b""#),
            [
                Kind::StrStart,
                Kind::StrText,
                Kind::SpliceStart,
                Kind::Ident,
                Kind::SpliceEnd,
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
            let end = kinds.iter().position(|&kind| kind == Kind::SpliceEnd);
            assert_eq!(
                kinds[end.expect("a splice's end")..],
                [Kind::SpliceEnd, Kind::StrText, Kind::StrEnd, Kind::Eof],
                "{source}"
            );
        }
        assert_eq!(kinds(r#""${'#'}""#)[2], Kind::Char);
        assert_eq!(
            kinds("\"<${f(\"<${n}>\")}>\"\ng")[5..],
            [Kind::Nested, Kind::Newline, Kind::Ident, Kind::Eof]
        );
        assert_eq!(
            kinds("(\"${f({a})}\"\ng)")[7..],
            [
                Kind::SpliceEnd,
                Kind::StrText,
                Kind::StrEnd,
                Kind::Newline,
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

    /// A whole string, its splices included: text that is no quote, backslash
    /// or dollar, an escape, a dollar that opens no splice, and a splice up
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
        assert!(strings > 10_000, "the repository's strings are found");
    }

    #[test]
    fn lexes_dot_after_integer_separately() {
        assert_eq!(
            kinds("1..3")[..3],
            [Kind::Number, Kind::DotDot, Kind::Number]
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
    }

    #[test]
    fn lexes_character_escapes() {
        assert_eq!(kinds(r"'\u{e9}'"), [Kind::Char, Kind::Eof]);
        assert_eq!(
            kinds(r"'\u{80}'..'\u{ff}'"),
            [Kind::Char, Kind::DotDot, Kind::Char, Kind::Eof]
        );
        assert_eq!(kinds(r"'\n'"), [Kind::Char, Kind::Eof]);
        assert_eq!(kinds(r"'\u{}'")[0], Kind::Error);
    }

    #[test]
    fn line_beginning_if_continues_unfinished_choice() {
        let newlines = |source: &str| {
            kinds(source)
                .iter()
                .filter(|&&kind| kind == Kind::Newline)
                .count()
        };
        let cases = [
            ("f(n)\nif a then b\nif c then d", 0),
            ("(x = if a then b\nif c then d\nelse e\nx)", 1),
            ("(if a return b\nif c return d\ne)", 2),
            ("(p if a then b\nif c then d\nq then e)", 1),
            ("(if a then b else c\nif d return e\nf)", 2),
            ("(x = a\nif c return d\nx)", 2),
            ("(p then a\nif c then d)", 1),
            ("(if a then (b\nif c return d\ne)\nif f then g\nelse h)", 2),
            (
                "(if a then \"${if b then c else d}\"\nif e then f\nelse g)",
                0,
            ),
        ];
        for (source, expected) in cases {
            assert_eq!(newlines(source), expected, "{source}");
        }
    }

    #[test]
    fn lexes_newline_between_line_end_and_start() {
        use Kind::{
            Arrow, CallParen, Dot, DotParen, Ident, LParen, Minus, Newline, RParen, TypeIdent,
        };
        assert_eq!(kinds("a\nb"), [Ident, Newline, Ident, Kind::Eof]);
        assert_eq!(kinds("a # note\n\n\nb")[..3], [Ident, Newline, Ident]);
        assert_eq!(kinds("a ->\nb"), [Ident, Arrow, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n  .b"), [Ident, Dot, Ident, Kind::Eof]);
        assert_eq!(kinds("a -\nb"), [Ident, Minus, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n-b"), [Ident, Newline, Minus, Ident, Kind::Eof]);
        assert_eq!(
            kinds("a\n- b"),
            [Ident, Newline, Kind::Apart, Ident, Kind::Eof]
        );
        assert_eq!(kinds("a ==\nb"), [Ident, Kind::EqEq, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n== b")[..3], [Ident, Newline, Kind::Apart]);
        assert_eq!(
            kinds("f(a,\nb)"),
            [
                Ident,
                CallParen,
                Ident,
                Kind::Comma,
                Ident,
                RParen,
                Kind::Eof
            ]
        );
        assert_eq!(
            kinds("[a\nb]"),
            [Kind::LBracket, Ident, Ident, Kind::RBracket, Kind::Eof]
        );
        assert_eq!(
            kinds("(a,\nb\n)"),
            [LParen, Ident, Kind::Comma, Ident, RParen, Kind::Eof]
        );
        assert_eq!(
            kinds("(a = b\nc\n)"),
            [
                LParen,
                Ident,
                Kind::Eq,
                Ident,
                Newline,
                Ident,
                RParen,
                Kind::Eof
            ]
        );
        assert_eq!(
            kinds("T.(a\nb\n)"),
            [
                TypeIdent,
                DotParen,
                Ident,
                Newline,
                Ident,
                RParen,
                Kind::Eof
            ]
        );
        assert_eq!(kinds("\"${a\nb}\"")[2..4], [Ident, Ident]);
        assert_eq!(kinds("\"${a\n}\"")[2..4], [Ident, Kind::SpliceEnd]);
        assert_eq!(kinds("a\n"), [Ident, Kind::Eof]);
    }

    #[test]
    fn lexes_operators_by_spacing() {
        use Kind::{Apart, Bang, Bar, EqEq, Minus, Star};
        for (source, at, kind) in [
            ("a - b", 1, Minus),
            ("a-b", 1, Minus),
            ("a- b", 1, Minus),
            ("a -b", 1, Apart),
            ("x = - b", 2, Apart),
            ("x = -b", 2, Minus),
            ("[-4, -5]", 1, Minus),
            ("!ready", 0, Bang),
            ("! ready", 0, Apart),
            ("a -\n  b", 1, Minus),
            ("a\n  - b", 2, Apart),
            ("a\n  -b", 2, Minus),
            ("a * b", 1, Star),
            ("[a, *rest]", 3, Star),
            ("[a, * rest]", 3, Apart),
            ("a *b", 1, Apart),
            ("{x, *}", 3, Star),
            ("a == b", 1, EqEq),
            ("a==b", 1, EqEq),
            ("[a, ==b]", 3, EqEq),
            ("a ==b", 1, Apart),
            ("[a, == b]", 3, Apart),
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
                Kind::SpliceStart,
                Ident,
                Kind::Colon,
                Lt,
                Number,
                Kind::SpliceEnd,
                Kind::SpliceStart,
                Ident
            ]
        );
    }
}
