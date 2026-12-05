//! The lexer: source text to tokens.
//!
//! Elements are separated by commas, so space means almost nothing: it only
//! parts words, and says what binds by adjacency. The grammar itself never
//! sees a space. Comments run from `#` to the end of the line and are space. A string is a run of pieces: text, and `${…}` splices whose contents
//! are ordinary tokens, so the lexer keeps a stack of where it is.
//!
//! A line of items or of a block ends with a [`Kind::Newline`]: where a line
//! break comes after a token a line can end with, and before one a line can
//! begin with, outside every bracket but a method block's `.(` and a plain
//! `(`, which may hold a block's lines. So a line runs on after `->`, `=`, a
//! comma or an operator, and into a next line beginning `.`, an infix
//! operator, `where`, `then`, `else` or a closing bracket, or `if` where
//! items are written, as a guard; a block's line beginning `if` begins an
//! `if`. A list, a record or a call spans lines freely.
//!
//! Whether `-`, `*` or `|` is a prefix or infix is the grammar's to say, by
//! where it stands, as in any expression grammar. What joins by adjacency is
//! read here, so the grammar reads kinds alone: a `(` against an operand is a
//! call's, [`Kind::CallParen`]; `.`, `..`, `.*` and `?` go against what they
//! join, or they are [`Kind::Detached`]; and a prefix `-` or `!`, a rest's
//! `*`, or a pattern's `==`, touches what it takes, or it is
//! [`Kind::Apart`]. Space never chooses between two
//! readings: each spelling has one, or none.

// Token recognition is clearer as one exhaustive byte match than as forwarding
// helpers cut to satisfy a line-count heuristic.
#![allow(clippy::too_many_lines)]

use super::ast::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A lowercase or `_`-led word: a term, a type variable, a field.
    Ident,
    /// A term name with its `!`: an effectful definition.
    EffectIdent,
    /// A capitalised word: a type or a constructor.
    TypeIdent,
    /// The wildcard `_` alone.
    Wild,
    /// `12`, `0xff`, `0b101`.
    Number,
    /// `1.5`, `2.0e3`: digits either side of a point.
    Decimal,
    /// `'c'`.
    Char,
    /// The opening quote of a string.
    StrStart,
    /// A run of text inside a string, escapes still written.
    StrText,
    /// `${` inside a string; ordinary tokens follow up to the matching `}`.
    SpliceStart,
    /// The `}` that closes a splice.
    SpliceEnd,
    /// The closing quote of a string.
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
    /// `..`, a range.
    DotDot,
    Dot,
    Colon,
    Arrow,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `<<`, a shift left.
    Shl,
    /// `>>`, a shift right.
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
    /// A character no token starts with, or a literal left unfinished. The
    /// parser reports it where it meets it.
    Error,
    /// A decimal's exponent marker and optional sign without digits.
    MissingExponentDigits,
    /// `.`, `..`, `.*` or `?` with space where it joins: an error.
    Detached,
    /// A prefix `-`, `!` or rest's `*` apart from what it takes, or a `-` or
    /// `*` touching what follows it but apart from the value before it: an
    /// error.
    Apart,
    /// The end of a line of items or of a body; see the module notes.
    Newline,
    /// The end of the text: every token stream ends with one.
    Eof,
}

impl Kind {
    /// Whether a line can end with this token: it ends a name, a literal, a
    /// bracket, a `?`, or a leave that takes no value.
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
        )
    }

    /// Whether a line beginning with this token goes on with the line
    /// before, as nothing a line holds begins with it. A `-` goes on only
    /// where space follows it; held to what follows, it negates. A closing
    /// bracket ends the line inside it, so a block's `)` may stand alone.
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
                | Self::Eq
                | Self::EqEq
                | Self::Ne
                | Self::Lt
                | Self::Le
                | Self::Gt
                | Self::Ge
                | Self::Shl
                | Self::Shr
                | Self::Plus
                | Self::Star
                | Self::Slash
                | Self::Percent
                | Self::Amp
                | Self::Bar
                | Self::Caret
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
    /// Return this token's byte range.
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

/// Where the lexer is: in ordinary text, or inside a splice `${…}` of a
/// string, counting the braces opened since, so the one that closes the
/// splice is told from a record's.
enum Mode {
    Splice { depth: u32 },
}

/// A bracket the lexer is inside: lines end within a method block, which
/// holds items as the top level does, and within a plain `(`, which may
/// hold a block's lines, and not within any other.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bracket {
    Items,
    Lines,
    Joined,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTooLarge;

impl std::fmt::Display for SourceTooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("source files must be smaller than 4 GiB")
    }
}

impl std::error::Error for SourceTooLarge {}

/// Split source text into compact tokens, retaining only source ranges and layout.
///
/// # Errors
///
/// Refuses a source whose byte offsets cannot fit in a token. Invalid source
/// characters are represented by [`Kind::Error`] for the parser to diagnose.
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
        modes: Vec::new(),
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
    modes: Vec<Mode>,
    brackets: Vec<Bracket>,
    space_before: bool,
    newline_before: bool,
    /// The kind of the last token pushed, a line's end among them.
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
                b'"' => {
                    self.at += 1;
                    self.push(Kind::StrStart, start);
                    self.string();
                }
                b'\'' => {
                    let kind = self.char_literal();
                    self.plain(kind, start);
                }
                b'0'..=b'9' => {
                    let kind = self.number();
                    self.plain(kind, start);
                }
                b'a'..=b'z' | b'_' => {
                    let kind = self.word();
                    self.plain(kind, start);
                }
                b'A'..=b'Z' => {
                    self.at += 1;
                    self.eat_word_chars();
                    self.plain(Kind::TypeIdent, start);
                }
                b'}' => {
                    self.at += 1;
                    match self.modes.last_mut() {
                        Some(Mode::Splice { depth }) if *depth == 0 => {
                            self.modes.pop();
                            self.push(Kind::SpliceEnd, start);
                            self.string();
                        }
                        Some(Mode::Splice { depth }) => {
                            *depth -= 1;
                            self.push(Kind::RBrace, start);
                        }
                        None => self.push(Kind::RBrace, start),
                    }
                }
                b'{' => {
                    self.at += 1;
                    if let Some(Mode::Splice { depth }) = self.modes.last_mut() {
                        *depth += 1;
                    }
                    self.push(Kind::LBrace, start);
                }
                _ => self.punctuation(start),
            }
        }
    }

    /// Push a token that is no bracket and is read the same whatever it is
    /// against: a word, a numeral, or an error.
    fn plain(&mut self, kind: Kind, start: usize) {
        self.break_line(kind);
        self.put(kind, start);
    }

    /// Push the token `kind`, lexed from `start`: after the line's end
    /// before it, if one ends there, read by what it is against, and
    /// opening or closing the bracket it is. Each caller names its kind, so
    /// that, inlined, what does not concern that kind falls away.
    #[expect(
        clippy::inline_always,
        reason = "inlined where its kind is known, it is only that kind's work"
    )]
    #[inline(always)]
    fn push(&mut self, kind: Kind, start: usize) {
        self.break_line(kind);
        // Only these are read by what they are against.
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
            // A method block's lines, or a block's: a plain `(` may hold
            // one, where a call's cannot.
            Kind::DotParen => self.brackets.push(Bracket::Items),
            Kind::LParen => self.brackets.push(Bracket::Lines),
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

    /// End the line before `kind`, just lexed, where a line break before it
    /// does.
    fn break_line(&mut self, kind: Kind) {
        if self.newline_before && self.is_line_end_before(kind) {
            let at = self.out.last().expect("a token before a line break").end;
            self.out.push(Token {
                kind: Kind::Newline,
                start: at,
                end: at,
            });
            self.last = Some(Kind::Newline);
        }
    }

    /// Append the token `kind`, from `start` to here.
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

    /// A token just lexed, read by what it is against: a `(` against an
    /// operand opens a call, and `.`, `..`, `.*` and `?` must be against what
    /// they join.
    fn classify(&self, kind: Kind) -> Kind {
        let operand = self.last.is_some_and(Kind::can_end_line);
        let (before, after) = (self.space_before, self.space_after());
        match kind {
            Kind::LParen if operand && !before => Kind::CallParen,
            // A section's dot begins an argument, after the call's `(` or a
            // `,`, touching the member it reads from the argument.
            Kind::Dot if !after && matches!(self.last, Some(Kind::CallParen | Kind::Comma)) => {
                Kind::Dot
            }
            Kind::Dot if before && !self.newline_before || after => Kind::Detached,
            Kind::DotDot if before || after => Kind::Detached,
            Kind::DotStar | Kind::Question if before => Kind::Detached,
            // A prefix touches its operand; an infix `-` has an operand
            // before it, spaced or touching on both sides alike.
            Kind::Minus | Kind::Star | Kind::EqEq if operand && before && !after => Kind::Apart,
            Kind::Minus | Kind::Bang | Kind::Star | Kind::EqEq if !operand && after => Kind::Apart,
            kind => kind,
        }
    }

    /// Whether space, a comment or the end of the text follows what was just
    /// lexed.
    fn space_after(&self) -> bool {
        self.bytes
            .get(self.at)
            .is_none_or(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r' | b'#'))
    }

    /// Whether the line break before `kind`, just lexed, ends a line.
    ///
    /// Where items are written, a line beginning `if` is a guard of the
    /// clause above; a block holds no clauses, so there it begins an `if`.
    fn is_line_end_before(&self, kind: Kind) -> bool {
        let bracket = self.brackets.last().copied();
        let items = bracket.is_none_or(|bracket| bracket == Bracket::Items);
        let lines = self.modes.is_empty() && (items || bracket == Some(Bracket::Lines));
        let touching_minus = kind == Kind::Minus && !self.space_after();
        let guard = kind == Kind::KwIf && items;
        lines
            && kind != Kind::Eof
            && self.last.is_some_and(Kind::can_end_line)
            && (!kind.can_continue_line() && !guard && (kind != Kind::Minus || touching_minus))
    }

    fn skip_space(&mut self) {
        while let Some(&byte) = self.bytes.get(self.at) {
            match byte {
                b' ' | b'\t' => self.at += 1,
                b'\n' | b'\r' => {
                    self.newline_before = true;
                    self.at += 1;
                }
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

    /// The pieces of a string after its opening quote or a splice's end, up
    /// to and including the closing quote or the next splice's start.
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
                self.modes.push(Mode::Splice { depth: 0 });
            }
            _ => {
                // Unterminated: what is left is an error token, and the
                // parser says where the string began.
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
                // `\u{...}` names a scalar by its hexadecimal digits; any
                // other escape is one character, which decoding checks.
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

    /// Where a `u{...}` escape at the cursor ends: `u`, `{`, one or more
    /// hexadecimal digits and `}`, as the tree-sitter grammar reads one.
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
            // A point with digits after it makes a decimal; `2.pow(k)`
            // and `1..3` keep their points for the grammar.
            if self.bytes.get(self.at) == Some(&b'.')
                && self.bytes.get(self.at + 1).is_some_and(u8::is_ascii_digit)
            {
                self.at += 1;
                self.eat_digits();
                if matches!(self.bytes.get(self.at), Some(b'e' | b'E')) {
                    self.at += 1;
                    if matches!(self.bytes.get(self.at), Some(b'+' | b'-')) {
                        self.at += 1;
                    }
                    if self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                        self.eat_digits();
                    } else {
                        return Kind::MissingExponentDigits;
                    }
                }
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
        // A trailing `!` is the effect colour, unless it begins `!=`.
        if self.bytes.get(self.at) == Some(&b'!') && self.bytes.get(self.at + 1) != Some(&b'=') {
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

/// The comments in `source`, each from its `#` to the end of its line.
///
/// A comment is space to the parser, so none is a token; each stands in a
/// gap between two of `tokens`, which [`lex`] made of `source`, where only
/// space and comments do.
///
/// # Panics
///
/// Panics where `tokens` were not made of `source`.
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

/// A byte offset in a source, which [`lex`] has checked is smaller than
/// 4 GiB before lexing it.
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

/// Which bytes a word is made of: letters, digits and `_`.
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

    fn kinds(src: &str) -> Vec<Kind> {
        lex(src).unwrap().into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn a_call_s_paren_is_against_what_it_calls() {
        assert_eq!(kinds("f(x)")[1], Kind::CallParen);
        assert_eq!(kinds("f (x)")[1], Kind::LParen);
        assert_eq!(kinds("f(a, b)")[3], Kind::Comma);
        assert_eq!(kinds("x .y")[1], Kind::Detached);
        assert_eq!(kinds("x\n  .y")[1], Kind::Dot);
    }

    #[test]
    fn a_section_s_dot_begins_an_argument_and_touches_its_member() {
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
        assert_eq!(
            kinds(r#""${{x: 1}.x}""#)[..],
            [
                Kind::StrStart,
                Kind::SpliceStart,
                Kind::LBrace,
                Kind::Ident,
                Kind::Colon,
                Kind::Number,
                Kind::RBrace,
                Kind::Dot,
                Kind::Ident,
                Kind::SpliceEnd,
                Kind::StrEnd,
                Kind::Eof
            ]
        );
        assert_eq!(
            kinds(r#""\"\${""#),
            [Kind::StrStart, Kind::StrText, Kind::StrEnd, Kind::Eof]
        );
    }

    #[test]
    fn numerals_keep_their_points_for_the_grammar() {
        assert_eq!(
            kinds("1..3")[..3],
            [Kind::Number, Kind::DotDot, Kind::Number]
        );
        assert_eq!(
            kinds("2.pow(k)")[..3],
            [Kind::Number, Kind::Dot, Kind::Ident]
        );
        assert_eq!(kinds("1.5e3")[0], Kind::Decimal);
        assert_eq!(kinds("0xffTrue")[0], Kind::Error);
        assert_eq!(kinds("0x")[0], Kind::Error);
    }

    #[test]
    fn a_character_literal_names_a_scalar_by_its_digits() {
        assert_eq!(kinds(r"'\u{e9}'"), [Kind::Char, Kind::Eof]);
        assert_eq!(
            kinds(r"'\u{80}'..'\u{ff}'"),
            [Kind::Char, Kind::DotDot, Kind::Char, Kind::Eof]
        );
        assert_eq!(kinds(r"'\n'"), [Kind::Char, Kind::Eof]);
        assert_eq!(kinds(r"'\u{}'")[0], Kind::Error);
    }

    #[test]
    fn lines_end_between_what_ends_one_and_what_begins_one() {
        use Kind::{
            Arrow, CallParen, Dot, DotParen, Ident, LParen, Minus, Newline, RParen, TypeIdent,
        };
        assert_eq!(kinds("a\nb"), [Ident, Newline, Ident, Kind::Eof]);
        assert_eq!(kinds("a # note\n\n\nb")[..3], [Ident, Newline, Ident]);
        // After what cannot end a line, and before what cannot begin one,
        // the line goes on.
        assert_eq!(kinds("a ->\nb"), [Ident, Arrow, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n  .b"), [Ident, Dot, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n- b"), [Ident, Minus, Ident, Kind::Eof]);
        assert_eq!(kinds("a\n-b"), [Ident, Newline, Minus, Ident, Kind::Eof]);
        // A call's, a list's and a record's brackets join their lines; a
        // method block holds lines of items, and a plain `(` a block's.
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
        assert_eq!(kinds("a\n"), [Ident, Kind::Eof]);
    }

    #[test]
    fn an_operator_is_one_kind_however_it_is_spaced_but_a_prefix_touches() {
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
            ("a\n  - b", 1, Minus),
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
    fn effect_names_keep_their_bang_but_not_a_comparison() {
        assert_eq!(kinds("f!")[0], Kind::EffectIdent);
        assert_eq!(kinds("a!=b")[..3], [Kind::Ident, Kind::Ne, Kind::Ident]);
        assert_eq!(kinds("_")[0], Kind::Wild);
        assert_eq!(kinds("_x")[0], Kind::Ident);
        assert_eq!(kinds("iffy")[0], Kind::Ident);
        assert_eq!(kinds("if")[0], Kind::KwIf);
    }

    /// `<<` and `>>` are one token where the two angles touch, and leave
    /// every other `<` and `>` as it was: the comparisons, `->`, and a
    /// splice's alignment.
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
            ("a\n  << b", &[Ident, Shl, Ident]),
            ("a\n  >> b", &[Ident, Shr, Ident]),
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
