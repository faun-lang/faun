//! The parts that the lexer splits a file into.

use super::ast::Span;
use faun_diagnostics::BYTE_ORDER_MARK;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `size` or `_unused`.
    Ident,
    /// `print!`.
    EffectIdent,
    /// `Nat`.
    TypeIdent,
    /// `_`.
    Wild,
    /// `12`, `0xff` or `0b101`.
    Number,
    /// `1.5` or `1e-4`.
    Decimal,
    Char,
    StrStart,
    /// The `a` and the `b` of `"a${x}b"`. An escape such as `\n` is still two
    /// characters.
    StrText,
    /// The `${` of `"a${x}b"`. Ordinary tokens follow, up to the `}`.
    InterpolationStart,
    InterpolationEnd,
    StrEnd,
    LParen,
    /// The `(` of `f(x)` and of `List(Nat)`. The one of `f (x)` is a `LParen`.
    CallParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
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
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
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
    /// What isn't a token, such as `;`, `0x` or the `'a` of `'ab`. It is empty
    /// at the end of a string that is never closed.
    Error,
    /// `1e` or `1e+`, which is an error.
    MissingExponentDigits,
    /// A `"`, `{`, `#` or `'"'` between a string's `${` and `}`, which is an
    /// error.
    Nested,
    /// The end of the file. It is always the last token.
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

    #[must_use]
    pub const fn is_opening(self) -> bool {
        matches!(
            self,
            Self::LParen | Self::CallParen | Self::LBracket | Self::LBrace
        )
    }

    #[must_use]
    pub const fn is_closing(self) -> bool {
        matches!(self, Self::RParen | Self::RBracket | Self::RBrace)
    }

    /// Whether a token such as `x`, `1`, `)` or `?` can end the `a` of `a + b`.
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
    #[inline]
    pub fn text(self, source: &str) -> &str {
        self.span().text(source)
    }

    /// Whether the token is the first on its row.
    pub(crate) fn begins_line(self, source: &str) -> bool {
        let before = &source[..usize::try_from(self.start).expect("u32 fits usize")];
        before
            .trim_start_matches(BYTE_ORDER_MARK)
            .bytes()
            .rev()
            .take_while(|&byte| byte != b'\n')
            .all(|byte| matches!(byte, b' ' | b'\t' | b'\r'))
    }
}
