//! The parts that the lexer splits a file into.

use super::ast::Span;
use faun_diagnostics::BYTE_ORDER_MARK;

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
