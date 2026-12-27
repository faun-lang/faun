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
use crate::code::{Code, Part, index, is_short, snake_case};
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::{fixes, literals, tokens};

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

// A matcher reads the complete file as well as tokens relative to the error.
impl<'a> std::ops::Deref for Unexpected<'a> {
    type Target = Code<'a>;

    fn deref(&self) -> &Self::Target {
        &self.code
    }
}

/// A failed guard rejects only the current explanation.
const fn require(condition: bool) -> Option<()> {
    if condition { Some(()) } else { None }
}

/// A suggested rewrite must fit on a single short line.
fn suggestion(written: String) -> Option<String> {
    is_short(&written).then_some(written)
}

/// An example containing several values is useful only when all can be shown.
fn commas<T: std::borrow::Borrow<str>>(items: impl Iterator<Item = Option<T>>) -> Option<String> {
    Some(items.collect::<Option<Vec<_>>>()?.join(", "))
}

impl<'a> Unexpected<'a> {
    fn row(&self) -> Part<'a> {
        self.row_from(self.at)
    }

    fn kinds<const N: usize>(&self, first: usize) -> [Kind; N] {
        std::array::from_fn(|i| self.kind_at(first + i))
    }

    fn previous(&self, end: usize, kind: Kind) -> Option<usize> {
        (self.line..end).rfind(|&at| self.kind_at(at) == kind)
    }

    fn operands(&self, operator: std::ops::Range<usize>) -> Option<[&'a str; 2]> {
        Some([
            self.operand_before(operator.start)?.shown()?,
            self.operand_from(operator.end)?.shown()?,
        ])
    }

    fn path_end(&self, first: usize) -> usize {
        let mut end = first + 1;
        while self.kinds(end) == [Kind::Dot, Kind::Ident] {
            end += 2;
        }
        end
    }

    pub(crate) fn error(&self) -> SyntaxError {
        self.known_mistake().unwrap_or_else(|| self.by_kind(None))
    }

    /// Returns the error if it explains a mistake, and `None` if it would only
    /// name the expected tokens.
    pub(crate) fn mistake(&self) -> Option<SyntaxError> {
        self.known_mistake()
            .or_else(|| self.likely_mistake().map(|error| self.by_kind(Some(error))))
    }

    /// Finds a mistake that is certain from the code, such as `&&`.
    pub(crate) fn known_mistake(&self) -> Option<SyntaxError> {
        self.unfinished_line()
            .or_else(|| self.braced_block())
            .or_else(|| self.continued_arm())
            .or_else(|| self.comment())
            .or_else(|| self.declaration())
            .or_else(|| self.keyword())
            .or_else(|| self.loop_with_a_header())
            .or_else(|| self.condition_after_its_value())
            .or_else(|| self.word_operator())
            .or_else(|| self.ternary())
            .or_else(|| self.fat_arrow())
            .or_else(|| self.operator(self.at.checked_sub(1)?))
            .or_else(|| self.operator(self.at))
            .or_else(|| self.misplaced_dot())
            .or_else(|| self.decimal_in_another_base())
            .or_else(|| self.unfinished_decimal())
    }

    /// Finds a mistake at a token that is valid elsewhere, such as the `=` of
    /// `if a = b`. It is used after [`Self::known_mistake`] finds none.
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

    // At a joint we already computed the likely mistake. Keep its message
    // unless a keyword, bracket or line boundary gives a more specific one.
    fn by_kind(&self, likely: Option<SyntaxError>) -> SyntaxError {
        match self.kind(0) {
            Kind::Error => self.unreadable(),
            Kind::MissingExponentDigits => self.here(literals::number_needs_exponent(self.text(0))),
            Kind::Nested => self.here(literals::interpolation_cannot_contain(self.text(0))),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(likely),
            kind if kind.is_closing() => self
                .misplaced_closing()
                .unwrap_or_else(|| self.misplaced_token(likely)),
            Kind::Eof => self.end_of_file(),
            _ if self.ends_row_early() => self.end_of_row(),
            _ => self.misplaced_token(likely),
        }
    }

    /// Whether the token begins a new row, but the parser expected more of the
    /// row before it, as for the `b` in `x = (a`, a newline and `b`.
    fn ends_row_early(&self) -> bool {
        self.follows_operand() && !self.kind(0).is_closing() && self.begins_row(self.at)
    }

    fn end_of_row(&self) -> SyntaxError {
        // In `x = (a`, a newline and `b = 2`, the `b` isn't indented, so the
        // `(` was never closed.
        if let Some(open) = self.opener()
            && self.expects("`,`")
            && self.column(self.at) == 0
        {
            return unclosed(self.tokens[open], self.source);
        }
        self.after_previous(self.with_comma(tokens::unexpected_end_of_line(self.expected)))
    }

    fn after_previous(&self, message: Message) -> SyntaxError {
        let end = self.tokens[self.at.saturating_sub(1)].end;
        SyntaxError::new(Span { start: end, end }, message)
    }

    fn misplaced_token(&self, likely: Option<SyntaxError>) -> SyntaxError {
        let is_item_keyword = matches!(
            self.kind(0),
            Kind::KwPackage | Kind::KwImport | Kind::KwExport | Kind::KwExpect | Kind::KwWhere
        );
        if is_item_keyword && (self.expects("an expression") || self.expects("a name")) {
            return self.here(tokens::unexpected_keyword(self.expected, self.text(0)));
        }
        likely.or_else(|| self.likely_mistake()).unwrap_or_else(|| {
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
        let Some(open) = begins_member.then(|| self.opener()).flatten() else {
            return error;
        };
        let written = || {
            let [before, after] = self.operands(self.at..self.at)?;
            (self.kind_at(open) != Kind::LBrace).then(|| format!("{before}, {after}"))
        };
        tokens::missing_comma(error, fixes::write_comma(written().as_deref()))
    }

    /// Returns the innermost bracket that is open before the token, if it's on
    /// the same line.
    pub(crate) fn opener(&self) -> Option<usize> {
        self.opener_before(self.at)
    }

    fn expects(&self, what: &str) -> bool {
        self.expected.contains(&what)
    }

    /// Returns the kind of the token `offset` after the unexpected one, or
    /// [`Kind::Eof`] outside the file.
    fn kind(&self, offset: isize) -> Kind {
        self.at
            .checked_add_signed(offset)
            .map_or(Kind::Eof, |at| self.kind_at(at))
    }

    fn text(&self, offset: isize) -> &str {
        self.at
            .checked_add_signed(offset)
            .map_or("", |at| self.text_at(at))
    }

    /// Returns the span of several tokens: `span(-1, 0)` contains the token and
    /// the one before it.
    fn span(&self, first: isize, last: isize) -> Span {
        let token = |offset| {
            let at = self.at.checked_add_signed(offset);
            at.and_then(|at| self.tokens.get(at))
                .unwrap_or(&self.tokens[self.at])
        };
        token(first).span().through(token(last).span())
    }

    fn here(&self, message: Message) -> SyntaxError {
        self.error_at(0, 0, message)
    }

    fn error_at(&self, first: isize, last: isize, message: Message) -> SyntaxError {
        SyntaxError::new(self.span(first, last), message)
    }

    fn touches_previous(&self) -> bool {
        self.at > 0 && self.touches_next(self.at - 1)
    }

    fn follows_operand(&self) -> bool {
        self.at > self.line && self.kind(-1).ends_operand()
    }

    fn begins_operand(&self, offset: isize) -> bool {
        self.kind(offset).begins_expression()
    }

    fn ends_row(&self, offset: isize) -> bool {
        self.at
            .checked_add_signed(offset + 1)
            .is_some_and(|next| self.kind(offset + 1) == Kind::Eof || self.begins_row(next))
    }
}
