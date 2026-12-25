use crate::ast::Span;
use crate::code::Code;
use crate::code::index;
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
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
mod types;

pub(crate) use brackets::unclosed;

pub(crate) struct Unexpected<'a> {
    pub(crate) code: Code<'a>,
    /// The index of the token the parser cannot continue with.
    pub(crate) at: usize,
    pub(crate) expected: &'a [&'static str],
}

impl Unexpected<'_> {
    /// A mistake at a token that Faun has, but not here.
    pub(crate) fn likely_mistake(&self) -> Option<SyntaxError> {
        let kind = self.kind(0)?;
        let open = self.opener();
        if let Some(error) = self.string_mistake(kind) {
            return Some(error);
        }
        if let Some(error) = self.unnamed_import().or_else(|| self.binding_after_where()) {
            return Some(error);
        }
        if let Some(error) = self.variable_with_arguments(kind) {
            return Some(error);
        }
        self.import_mistake(kind)
            .or_else(|| self.binding_mistake(kind))
            .or_else(|| self.definition_mistake(kind, open))
            .or_else(|| self.type_mistake(kind))
            .map(|message| SyntaxError::new(self.span(0, 0), message))
            .or_else(|| self.branch_mistake(kind, open))
            .or_else(|| self.value_mistake(kind, open))
    }

    /// Reports a keyword, operator or comment that Faun does not have.
    fn foreign(&self) -> Option<SyntaxError> {
        self.comment()
            .or_else(|| self.declaration())
            .or_else(|| self.keyword())
            .or_else(|| self.loop_with_a_header())
            .or_else(|| self.condition_after_its_value())
            .or_else(|| self.word_operator())
            .or_else(|| self.ternary())
            .or_else(|| self.fat_arrow())
            .or_else(|| self.operator(-1))
            .or_else(|| self.operator(0))
    }

    pub(crate) fn error(&self) -> SyntaxError {
        self.known_mistake().unwrap_or_else(|| self.in_faun())
    }

    /// Reports a mistake with a fix, and nothing where only the expected
    /// token would be named.
    pub(crate) fn mistake(&self) -> Option<SyntaxError> {
        self.known_mistake()
            .or_else(|| self.likely_mistake().map(|_| self.in_faun()))
    }

    /// Reports a mistake that says more than which token was expected.
    pub(crate) fn known_mistake(&self) -> Option<SyntaxError> {
        self.unfinished_line()
            .or_else(|| self.braced_block())
            .or_else(|| self.continued_arm())
            .or_else(|| self.foreign())
            .or_else(|| self.misplaced_dot())
            .or_else(|| self.decimal_in_another_base())
            .or_else(|| self.unfinished_decimal())
    }

    fn in_faun(&self) -> SyntaxError {
        let token = self.code.tokens[self.at];
        match token.kind {
            Kind::Error => self.unreadable(token),
            Kind::MissingExponentDigits => SyntaxError::new(
                token.span(),
                literals::number_needs_exponent(token.text(self.code.source)),
            ),
            // An interpolation ends at its first `}` and contains no quote, so that a
            // string is read without reading the code inside it.
            Kind::Nested => SyntaxError::new(
                token.span(),
                literals::interpolation_cannot_contain(token.text(self.code.source)),
            ),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(token),
            kind if kind.is_closing() => self
                .misplaced_closing(token)
                .unwrap_or_else(|| self.other(token)),
            Kind::Eof => self.end_of_file(token),
            // A row outside the bracket is no other member of it.
            _ if self.ends_line_before(token) => {
                if let Some(open) = self.opener()
                    && self.expects("`,`")
                    && self.code.column(self.at) == 0
                {
                    return unclosed(self.code.tokens[open], self.code.source);
                }
                let end = self.code.tokens[self.at - 1].end;
                SyntaxError::new(
                    Span::new(index(end), index(end)),
                    self.with_comma(tokens::unexpected_end_of_line(self.expected)),
                )
            }
            _ => self.other(token),
        }
    }

    fn other(&self, token: Token) -> SyntaxError {
        let text = token.text(self.code.source);
        let is_item_keyword = matches!(
            token.kind,
            Kind::KwPackage | Kind::KwImport | Kind::KwExport | Kind::KwExpect | Kind::KwWhere
        );
        let is_mistaken_name =
            is_item_keyword && (self.expects("an expression") || self.expects("a name"));
        if is_mistaken_name {
            let message = tokens::unexpected_keyword(self.expected, text);
            return SyntaxError::new(token.span(), message);
        }
        self.likely_mistake().unwrap_or_else(|| {
            let message = tokens::unexpected_token(self.expected, text);
            SyntaxError::new(token.span(), self.with_comma(message))
        })
    }

    /// Adds to `error` that a comma is missing, where the token begins another
    /// member of a list, a call, a record or a tuple.
    fn with_comma(&self, error: Message) -> Message {
        let begins_member = self.expects("`,`")
            && !self.expects("`then`")
            && self.follows_operand()
            && self.begins_operand(0);
        let Some(open) = self.opener().filter(|_| begins_member) else {
            return error;
        };
        let written = (self.code.tokens[open].kind != Kind::LBrace)
            .then(|| {
                let before = self.code.operand_before(self.at)?;
                let after = self.code.operand_from(self.at)?;
                Some(format!("{before}, {after}"))
            })
            .flatten();
        tokens::missing_comma(error, fixes::write_comma(written.as_deref()))
    }

    /// The index of the innermost bracket open before this token, within its
    /// line of items.
    pub(crate) fn opener(&self) -> Option<usize> {
        let mut closed = 0_usize;
        (self.code.line..self.at).rev().find(|&at| {
            let kind = self.code.tokens[at].kind;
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

    /// Tokens are counted from the unexpected one, which is at 0.
    fn token(&self, offset: isize) -> Option<Token> {
        let at = self.at.checked_add_signed(offset)?;
        self.code.tokens.get(at).copied()
    }

    fn kind(&self, offset: isize) -> Option<Kind> {
        self.token(offset).map(|token| token.kind)
    }

    pub(crate) fn text(&self, offset: isize) -> &str {
        self.token(offset)
            .map_or("", |token| token.text(self.code.source))
    }

    /// Whether the token at `offset` touches the one after it.
    fn touches(&self, offset: isize) -> bool {
        self.token(offset)
            .zip(self.token(offset + 1))
            .is_some_and(|(token, next)| token.end == next.start)
    }

    pub(crate) fn span(&self, first: isize, last: isize) -> Span {
        let token = |offset| self.token(offset).unwrap_or(self.code.tokens[self.at]);
        token(first).span().through(token(last).span())
    }

    fn follows_operand(&self) -> bool {
        self.at > self.code.line && self.kind(-1).is_some_and(Kind::ends_operand)
    }

    fn begins_operand(&self, offset: isize) -> bool {
        self.kind(offset).is_some_and(Kind::begins_expression)
    }

    /// Whether the token at `offset` is the last on its line.
    fn ends_line_after(&self, offset: isize) -> bool {
        self.token(offset + 1)
            .is_none_or(|next| next.kind == Kind::Eof || self.code.is_first_on_line(next))
    }

    /// Whether `token` begins a line after an operand, where no closing
    /// bracket carries the line on, so what was expected was missing.
    fn ends_line_before(&self, token: Token) -> bool {
        self.at > self.code.line
            && self.follows_operand()
            && !token.kind.is_closing()
            && self.code.is_first_on_line(token)
    }

    /// The index of the token at `offset` from the unexpected one.
    pub(crate) fn index(&self, offset: isize) -> Option<usize> {
        self.at
            .checked_add_signed(offset)
            .filter(|&at| at >= self.code.line && at < self.code.tokens.len())
    }

    pub(crate) fn begins_line(&self, offset: isize) -> bool {
        let Some(at) = self.at.checked_add_signed(offset) else {
            return false;
        };
        at == self.code.line
            || at > self.code.line
                && (self.code.tokens[at - 1].kind == Kind::LParen
                    || self.code.is_first_on_line(self.code.tokens[at]))
    }
}
