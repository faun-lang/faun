//! Finds the mistake behind a token the parser cannot continue with.
//!
//! [`foreign`](super::foreign) goes first: it recognises what is written as
//! another language would write it.

use super::ast::Span;
use super::error::SyntaxError;
use super::grammar::{can_begin_expr, is_name};
use super::lex::{BYTE_ORDER_MARK, Kind, Token};
use super::literal::decode_text;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::expressions::{self, Member};
use faun_diagnostics::syntax::{blocks, fixes, literals, patterns, tokens};

pub(crate) struct Unexpected<'a> {
    pub(crate) tokens: &'a [Token],
    /// The index of the first token of the line of items the parser is in.
    pub(crate) line: usize,
    /// The index of the token the parser cannot continue with.
    pub(crate) at: usize,
    pub(crate) source: &'a str,
    pub(crate) expected: &'a [&'static str],
}

impl Unexpected<'_> {
    pub(crate) fn error(&self) -> SyntaxError {
        self.known_mistake().unwrap_or_else(|| self.in_faun())
    }

    /// Reports a mistake with a fix, and nothing where only the expected
    /// token would be named.
    pub(crate) fn mistake(&self) -> Option<SyntaxError> {
        self.known_mistake()
            .or_else(|| self.likely_fix().map(|_| self.in_faun()))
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

    /// An operator at a line's end continues it with the next line, which
    /// fails only after the next definition's name.
    fn unfinished_line(&self) -> Option<SyntaxError> {
        if !matches!(
            self.kind(0),
            Some(Kind::Colon | Kind::Eq | Kind::Arrow | Kind::CallParen)
        ) {
            return None;
        }
        let name = match self.kind(-1)? {
            Kind::RParen => (self.line..self.at)
                .rev()
                .find(|&at| self.tokens[at].kind.is_opening())?
                .checked_sub(1)?,
            _ => self.at.checked_sub(1)?,
        };
        let last = *self.tokens.get(name.checked_sub(1)?)?;
        let begins_definition = name > self.line
            && is_name(self.tokens[name].kind)
            && self.is_first_on_line(self.tokens[name])
            && self.column(name) <= self.column(self.line);
        let is_unfinished =
            !last.kind.ends_operand() && !last.kind.is_opening() && last.kind != Kind::Comma;
        (begins_definition && is_unfinished)
            .then(|| SyntaxError::new(last.span(), tokens::unfinished_line(last.text(self.source))))
    }

    /// An arm whose pattern begins `-1` or `==name`, which the result above
    /// takes as an operator and its operand.
    fn continued_arm(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::KwThen) || !self.expects("a new line") {
            return None;
        }
        let first = (self.line..self.at)
            .rev()
            .find(|&at| self.is_first_on_line(self.tokens[at]))?;
        let operator = self.tokens[first];
        if first == self.line || !matches!(operator.kind, Kind::Minus | Kind::EqEq) {
            return None;
        }
        let first = isize::try_from(first).ok()? - isize::try_from(self.at).ok()?;
        let pattern = self.span(first, -1);
        let message = if operator.kind == Kind::Minus {
            patterns::negative_begins_line(pattern.text(self.source))
        } else {
            patterns::comparison_begins_line(self.span(first + 1, -1).text(self.source))
        };
        Some(SyntaxError::new(pattern, message))
    }

    /// Braces around a block's lines, which are read as a record's fields.
    fn braced_block(&self) -> Option<SyntaxError> {
        let open = self.opener()?;
        let is_block = self.tokens[open].kind == Kind::LBrace
            && self.begins_body(open)
            && !self.begins_record(open + 1);
        is_block.then(|| SyntaxError::new(self.tokens[open].span(), blocks::block_in_braces()))
    }

    /// Whether what is at `at` is the body of a function or a lambda, or what
    /// a condition chooses.
    fn begins_body(&self, at: usize) -> bool {
        let Some(before) = at.checked_sub(1).filter(|&before| before >= self.line) else {
            return false;
        };
        match self.tokens[before].kind {
            Kind::Arrow | Kind::KwThen | Kind::KwElse => true,
            Kind::Bar => (self.line..before)
                .rev()
                .find(|&at| self.tokens[at].kind == Kind::Bar)
                .and_then(|open| self.tokens.get(open.checked_sub(1)?))
                .is_some_and(|before| {
                    matches!(before.kind, Kind::CallParen | Kind::Comma | Kind::Eq)
                }),
            _ => false,
        }
    }

    /// Whether the tokens after a `{` are more likely fields than lines.
    fn begins_record(&self, first: usize) -> bool {
        let kind = |at: usize| self.tokens.get(at).map_or(Kind::Eof, |token| token.kind);
        match kind(first) {
            Kind::Ident => {}
            // In other languages a string is a key, and `{...r}` copies a record.
            Kind::RBrace | Kind::Star | Kind::Wild | Kind::StrStart | Kind::Dot | Kind::Eof => {
                return true;
            }
            _ => return false,
        }
        let mut after = first + 1;
        while kind(after) == Kind::Dot && kind(after + 1) == Kind::Ident {
            after += 2;
        }
        match kind(after) {
            Kind::Colon | Kind::Comma | Kind::RBrace | Kind::Ident | Kind::Eof => true,
            // `{r | x = 1}` updates a record in other languages.
            Kind::Bar => matches!(kind(after + 2), Kind::Eq | Kind::Colon),
            _ => false,
        }
    }

    pub(crate) fn column(&self, token: usize) -> usize {
        self.source[..index(self.tokens[token].start)]
            .trim_start_matches(BYTE_ORDER_MARK)
            .bytes()
            .rev()
            .take_while(|&byte| byte != b'\n')
            .count()
    }

    fn in_faun(&self) -> SyntaxError {
        let token = self.tokens[self.at];
        match token.kind {
            Kind::Error => self.unreadable(token),
            Kind::MissingExponentDigits => {
                SyntaxError::new(token.span(), literals::numeral_needs_exponent())
            }
            // A splice ends at its first `}` and contains no quote, so that a
            // string is read without reading the code inside it.
            Kind::Nested => SyntaxError::new(
                token.span(),
                literals::splice_cannot_contain(token.text(self.source)),
            ),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(token),
            Kind::RParen if self.is_unopened() => {
                SyntaxError::new(token.span(), tokens::unopened(")", "("))
            }
            Kind::RBracket if self.is_unopened() => {
                SyntaxError::new(token.span(), tokens::unopened("]", "["))
            }
            Kind::RBrace if self.is_unopened() => {
                SyntaxError::new(token.span(), tokens::unopened("}", "{"))
            }
            Kind::Eof => self.end_of_file(token),
            _ if self.ends_line_before(token) => {
                let end = self.tokens[self.at - 1].end;
                SyntaxError::new(
                    Span::new(index(end), index(end)),
                    tokens::unexpected_end_of_line(self.expected),
                )
            }
            _ => self.other(token),
        }
    }

    fn misplaced_lambda(&self, token: Token) -> SyntaxError {
        match (self.kind(-2), self.kind(-1)) {
            (Some(Kind::CallParen | Kind::Comma), Some(Kind::Bar)) => {
                SyntaxError::new(self.span(-1, 0), expressions::lambda_needs_parameter())
            }
            (_, Some(Kind::Bar)) => self.other(token),
            _ => SyntaxError::new(token.span(), expressions::lambda_outside_call()),
        }
    }

    fn is_unopened(&self) -> bool {
        self.opener().is_none() && self.expects("a new line")
    }

    /// An unfinished line at the end of the file is first of all one whose
    /// bracket is still open.
    fn end_of_file(&self, token: Token) -> SyntaxError {
        if let Some(open) = self.opener() {
            return unclosed(self.tokens[open], self.source);
        }
        let end = self.token(-1).map_or(token.start, |last| last.end);
        SyntaxError::new(
            Span { start: end, end },
            tokens::unexpected_end_of_file(self.expected),
        )
    }

    fn other(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        let is_item_keyword = matches!(
            token.kind,
            Kind::KwPackage | Kind::KwImport | Kind::KwExport | Kind::KwExpect | Kind::KwWhere
        );
        let is_mistaken_name =
            is_item_keyword && (self.expects("an expression") || self.expects("a name"));
        let message = if is_mistaken_name {
            tokens::unexpected_keyword(self.expected, text)
        } else {
            tokens::unexpected_token(self.expected, text, self.likely_fix())
        };
        SyntaxError::new(token.span(), message)
    }

    /// The lexer does not say why it could not read a token.
    fn unreadable(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        let message = match text.chars().next() {
            None => return self.unterminated_string(),
            Some('\'') => return self.unreadable_character(token),
            Some('0'..='9') => unreadable_numeral(text),
            Some(';') if self.ends_line_after(0) => tokens::semicolon_after_line(),
            Some(';') => tokens::semicolon_between_lines(),
            Some('`') => self.backtick(),
            Some('\\') if self.kind(1) == Some(Kind::Ident) => {
                tokens::backslash_before_name(self.text(1))
            }
            Some(character) => tokens::unknown_character(character),
        };
        SyntaxError::new(token.span(), message)
    }

    /// A quote of a template string, or of a function between its operands.
    fn backtick(&self) -> Message {
        tokens::backtick(match (self.follows_operand(), self.text(1), self.text(2)) {
            (true, "mod" | "rem", "`") => fixes::write_remainder(),
            (true, "div", "`") => fixes::write_division(),
            (true, function, "`") => fixes::call_function(function),
            _ => fixes::write_double_quotes(),
        })
    }

    fn unterminated_string(&self) -> SyntaxError {
        let mut ended = 0_usize;
        let opening = self.tokens[..self.at]
            .iter()
            .rev()
            .find(|token| match token.kind {
                Kind::StrEnd => {
                    ended += 1;
                    false
                }
                Kind::StrStart if ended > 0 => {
                    ended -= 1;
                    false
                }
                kind => kind == Kind::StrStart,
            })
            .copied()
            .unwrap_or(self.tokens[self.at]);
        SyntaxError::new(opening.span(), literals::unclosed_string())
    }

    fn unreadable_character(&self, token: Token) -> SyntaxError {
        let start = token.span().start;
        let line = self.source[index(start)..]
            .lines()
            .next()
            .unwrap_or_default();
        let Some(length) = line[1..].find('\'') else {
            return SyntaxError::new(token.span(), literals::unclosed_character());
        };
        let text = &line[1..=length];
        let span = Span::new(index(start), index(start) + length + 2);
        if text == "\\" {
            return SyntaxError::new(token.span(), literals::backslash_character());
        }
        if let Err(mut error) = decode_text(text) {
            error.span.start += start + 1;
            error.span.end += start + 1;
            error.late = None;
            return error;
        }
        let message = if text.is_empty() {
            literals::empty_character()
        } else {
            literals::several_characters(text)
        };
        SyntaxError::new(span, message)
    }

    /// A `.` that begins a decimal or, outside a call, a section.
    fn misplaced_dot(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Dot) {
            return None;
        }
        if self.follows_operand() {
            return None;
        }
        if self.touches(0) && self.kind(1) == Some(Kind::Number) {
            return Some(SyntaxError::new(
                self.span(0, 1),
                literals::decimal_needs_whole(self.text(1)),
            ));
        }
        self.kind(1)
            .is_some_and(is_name)
            .then(|| self.misplaced_section())
    }

    /// A numeral and a `.` with no member after it, as other languages write
    /// a decimal.
    fn unfinished_decimal(&self) -> Option<SyntaxError> {
        let token = self.tokens[self.at];
        let ends_line = token.kind == Kind::Eof || self.is_first_on_line(token);
        if self.kind(-1) != Some(Kind::Dot)
            || self.kind(-2) != Some(Kind::Number)
            || !self.touches(-2)
            || !ends_line && is_name(token.kind)
        {
            return None;
        }
        let digits = self.text(-2);
        let message = if has_radix(digits) {
            literals::decimal_in_another_base()
        } else {
            literals::decimal_needs_fraction(digits, "")
        };
        Some(SyntaxError::new(self.span(-2, -1), message))
    }

    /// `0x1.8p3`, whose digits after the point are no member.
    fn decimal_in_another_base(&self) -> Option<SyntaxError> {
        let is_decimal = self.kind(-2) == Some(Kind::Number)
            && self.kind(-1) == Some(Kind::Dot)
            && self.touches(-2)
            && self.touches(-1)
            && self.text(0).starts_with(|c: char| c.is_ascii_digit())
            && has_radix(self.text(-2));
        is_decimal.then(|| SyntaxError::new(self.span(-2, 0), literals::decimal_in_another_base()))
    }

    fn misplaced_section(&self) -> SyntaxError {
        let member = self.text(1);
        let member = if self.kind(2) == Some(Kind::CallParen) {
            Member::Method(member)
        } else {
            Member::Field(member)
        };
        SyntaxError::new(self.span(0, 1), expressions::section_outside_call(member))
    }

    /// The index of the innermost bracket open before this token, within its
    /// line of items.
    pub(crate) fn opener(&self) -> Option<usize> {
        let mut closed = 0_usize;
        (self.line..self.at).rev().find(|&at| {
            let kind = self.tokens[at].kind;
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

    pub(crate) fn expects(&self, what: &str) -> bool {
        self.expected.contains(&what)
    }

    /// Tokens are counted from the unexpected one, which is at 0.
    pub(crate) fn token(&self, offset: isize) -> Option<Token> {
        let at = self.at.checked_add_signed(offset)?;
        self.tokens.get(at).copied()
    }

    pub(crate) fn kind(&self, offset: isize) -> Option<Kind> {
        self.token(offset).map(|token| token.kind)
    }

    pub(crate) fn text(&self, offset: isize) -> &str {
        self.token(offset)
            .map_or("", |token| token.text(self.source))
    }

    /// Whether the token at `offset` touches the one after it.
    pub(crate) fn touches(&self, offset: isize) -> bool {
        self.token(offset)
            .zip(self.token(offset + 1))
            .is_some_and(|(token, next)| token.end == next.start)
    }

    pub(crate) fn span(&self, first: isize, last: isize) -> Span {
        let token = |offset| self.token(offset).unwrap_or(self.tokens[self.at]);
        token(first).span().through(token(last).span())
    }

    pub(crate) fn follows_operand(&self) -> bool {
        self.at > self.line && self.kind(-1).is_some_and(Kind::ends_operand)
    }

    pub(crate) fn begins_operand(&self, offset: isize) -> bool {
        self.kind(offset).is_some_and(can_begin_expr)
    }

    pub(crate) fn is_first_on_line(&self, token: Token) -> bool {
        token.begins_line(self.source)
    }

    /// Whether the token at `offset` is the last on its line.
    pub(crate) fn ends_line_after(&self, offset: isize) -> bool {
        self.token(offset + 1)
            .is_none_or(|next| next.kind == Kind::Eof || self.is_first_on_line(next))
    }

    /// Whether `token` begins a line after an operand, where no closing
    /// bracket carries the line on, so what was expected was missing.
    fn ends_line_before(&self, token: Token) -> bool {
        self.at > self.line
            && self.follows_operand()
            && !token.kind.is_closing()
            && self.is_first_on_line(token)
    }
}

pub(crate) fn unclosed(open: Token, source: &str) -> SyntaxError {
    let close = match open.kind {
        Kind::LBracket => "]",
        Kind::LBrace => "}",
        _ => ")",
    };
    SyntaxError::new(open.span(), tokens::unclosed(open.text(source), close))
}

fn has_radix(numeral: &str) -> bool {
    numeral.starts_with("0x") || numeral.starts_with("0b")
}

fn unreadable_numeral(text: &str) -> Message {
    let radix = match text.get(..2) {
        Some("0x") => 16,
        Some("0b") => 2,
        _ => 10,
    };
    let (prefix, digits) = text.split_at(if radix == 10 { 0 } else { 2 });
    let mut may_have_exponent = true;
    let is_wrong = |c: &char| match c {
        '.' | '+' | '-' => false,
        'e' | 'E' if radix == 10 && may_have_exponent => {
            may_have_exponent = false;
            false
        }
        c => !c.is_digit(radix),
    };
    let Some(wrong) = digits.chars().find(is_wrong) else {
        return literals::numeral_needs_digits(prefix);
    };
    let plain = digits.replace('_', "");
    if digits.contains('_') && plain.chars().all(|c| c.is_digit(radix)) {
        return literals::numeral_with_underscore(&format!("{prefix}{plain}"));
    }
    literals::numeral_with_character(wrong)
}

fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}
