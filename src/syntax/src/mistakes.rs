//! Explains why the parser couldn't continue at a token.
//!
//! The parser knows only that it expected, say, `)` or an operator and found
//! `&&`. This module looks at the tokens around it for a mistake that people
//! make, often one from another language, and suggests the Faun for it:
//!
//! ```text
//! error: unknown operator `&&`
//! help: write `a & b`
//! ```
//!
//! If it finds none, the error names the expected tokens. Each file below
//! explains one kind of mistake. A wrong suggestion is worse than none, so
//! they suggest code only where what was meant is clear.

use crate::ast::Span;
use crate::code::Code;
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes;
use faun_diagnostics::syntax::literals;
use faun_diagnostics::syntax::tokens;

mod assertions;
mod assignments;
mod brackets;
mod calls;
mod characters;
mod conditions;
mod declarations;
mod definitions;
mod imports;
mod keywords;
mod lambdas;
mod loops;
mod numbers;
mod operators;
mod positions;
mod records;
mod strings;
mod types;

pub(crate) use brackets::unclosed;

/// A token that the parser can't continue with. Comments in this module call
/// it "the token".
pub(crate) struct Unexpected<'a> {
    pub(crate) code: Code<'a>,
    /// The index of the token.
    pub(crate) at: usize,
    /// What could have been here instead, such as `` `then` `` or
    /// `an expression`.
    pub(crate) expected: &'a [&'static str],
}

impl Unexpected<'_> {
    pub(crate) fn error(&self) -> SyntaxError {
        self.known_mistake().unwrap_or_else(|| self.by_kind())
    }

    /// Returns `None` if the error would only name the expected tokens.
    pub(crate) fn mistake(&self) -> Option<SyntaxError> {
        self.known_mistake()
            .or_else(|| self.likely_mistake().map(|_| self.by_kind()))
    }

    /// Finds a mistake that doesn't depend on what kind of token this is.
    pub(crate) fn known_mistake(&self) -> Option<SyntaxError> {
        self.unfinished_line()
            .or_else(|| self.braced_block())
            .or_else(|| self.continued_arm())
            .or_else(|| self.foreign_syntax())
            .or_else(|| self.misplaced_dot())
            .or_else(|| self.decimal_in_another_base())
            .or_else(|| self.unfinished_decimal())
    }

    fn foreign_syntax(&self) -> Option<SyntaxError> {
        self.comment()
            .or_else(|| self.declaration())
            .or_else(|| self.keyword())
            .or_else(|| self.loop_with_a_header())
            .or_else(|| self.condition_after_its_value())
            .or_else(|| self.word_operator())
            .or_else(|| self.ternary())
            .or_else(|| self.fat_arrow())
            .or_else(|| self.operator(self.at.checked_sub(1)?))
            .or_else(|| self.operator(self.at))
    }

    /// Finds a mistake at a token that is valid elsewhere, such as the `=` of
    /// `if a = b`.
    pub(crate) fn likely_mistake(&self) -> Option<SyntaxError> {
        let kind = self.kind(0);
        let open = self.opener();
        self.string_mistake(kind)
            .or_else(|| self.unnamed_import())
            .or_else(|| self.binding_after_where())
            .or_else(|| self.variable_with_arguments(kind))
            .or_else(|| {
                self.import_mistake(kind)
                    .or_else(|| self.binding_mistake(kind))
                    .or_else(|| self.definition_mistake(kind, open))
                    .or_else(|| self.type_mistake(kind))
                    .map(|message| self.here(message))
            })
            .or_else(|| self.branch_mistake(kind, open))
            .or_else(|| self.value_mistake(kind, open))
    }

    fn by_kind(&self) -> SyntaxError {
        match self.kind(0) {
            Kind::Error => self.unreadable(),
            Kind::MissingExponentDigits => self.here(literals::number_needs_exponent(self.text(0))),
            Kind::Nested => self.here(literals::interpolation_cannot_contain(self.text(0))),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(),
            kind if kind.is_closing() => self
                .misplaced_closing()
                .unwrap_or_else(|| self.misplaced_token()),
            Kind::Eof => self.end_of_file(),
            _ if self.ends_row_early() => self.end_of_row(),
            _ => self.misplaced_token(),
        }
    }

    /// Whether the row before the token is complete, but the parser expected
    /// more of it, as in `x = (a` where the next row begins with `b`.
    fn ends_row_early(&self) -> bool {
        self.follows_operand() && !self.kind(0).is_closing() && self.code.begins_row(self.at)
    }

    fn end_of_row(&self) -> SyntaxError {
        // A row that isn't indented can't be in the bracket.
        if let Some(open) = self.opener()
            && self.expects("`,`")
            && self.code.column(self.at) == 0
        {
            return unclosed(self.code.tokens[open], self.code.source);
        }
        let end = self.code.tokens[self.at - 1].end;
        SyntaxError::new(
            Span { start: end, end },
            self.with_comma(tokens::unexpected_end_of_line(self.expected)),
        )
    }

    fn misplaced_token(&self) -> SyntaxError {
        let is_item_keyword = matches!(
            self.kind(0),
            Kind::KwPackage | Kind::KwImport | Kind::KwExport | Kind::KwExpect | Kind::KwWhere
        );
        if is_item_keyword && (self.expects("an expression") || self.expects("a name")) {
            return self.here(tokens::unexpected_keyword(self.expected, self.text(0)));
        }
        self.likely_mistake().unwrap_or_else(|| {
            let message = tokens::unexpected_token(self.expected, self.text(0));
            self.here(self.with_comma(message))
        })
    }

    /// Adds "write `1, 2`" to the error for `[1 2]`.
    fn with_comma(&self, error: Message) -> Message {
        let begins_member = self.expects("`,`")
            && !self.expects("`then`")
            && self.follows_operand()
            && self.begins_operand(0);
        let Some(open) = self.opener().filter(|_| begins_member) else {
            return error;
        };
        let written = || {
            let before = self.code.operand_before(self.at)?.shown()?;
            let after = self.code.operand_from(self.at)?.shown()?;
            (self.code.kind_at(open) != Kind::LBrace).then(|| format!("{before}, {after}"))
        };
        tokens::missing_comma(error, fixes::write_comma(written().as_deref()))
    }

    /// Returns the innermost bracket that is open before the token, if it's on
    /// the same line.
    pub(crate) fn opener(&self) -> Option<usize> {
        let mut closed = 0_usize;
        (self.code.line..self.at).rev().find(|&at| {
            let kind = self.code.kind_at(at);
            if kind.is_closing() {
                closed += 1;
            } else if kind.is_opening() {
                if closed == 0 {
                    return true;
                }
                closed -= 1;
            }
            false
        })
    }

    fn expects(&self, what: &str) -> bool {
        self.expected.contains(&what)
    }

    /// Returns the kind of the token `offset` after the unexpected one, or
    /// [`Kind::Eof`] outside the file.
    fn kind(&self, offset: isize) -> Kind {
        self.at
            .checked_add_signed(offset)
            .map_or(Kind::Eof, |at| self.code.kind_at(at))
    }

    fn text(&self, offset: isize) -> &str {
        self.at
            .checked_add_signed(offset)
            .map_or("", |at| self.code.text_at(at))
    }

    /// Returns the span from the token at offset `first` to the one at `last`.
    fn span(&self, first: isize, last: isize) -> Span {
        let token = |offset| {
            let at = self.at.checked_add_signed(offset);
            at.and_then(|at| self.code.tokens.get(at))
                .unwrap_or(&self.code.tokens[self.at])
        };
        token(first).span().through(token(last).span())
    }

    /// Returns an error at the token.
    fn here(&self, message: Message) -> SyntaxError {
        SyntaxError::new(self.span(0, 0), message)
    }

    /// Whether there is no space between the token and the one before.
    fn touches_previous(&self) -> bool {
        self.at > 0 && self.code.touches_next(self.at - 1)
    }

    fn follows_operand(&self) -> bool {
        self.at > self.code.line && self.kind(-1).ends_operand()
    }

    fn begins_operand(&self, offset: isize) -> bool {
        self.kind(offset).begins_expression()
    }

    /// Whether the token at `offset` is the last on its row.
    fn ends_row(&self, offset: isize) -> bool {
        self.at
            .checked_add_signed(offset + 1)
            .is_some_and(|next| self.kind(offset + 1) == Kind::Eof || self.code.begins_row(next))
    }
}
