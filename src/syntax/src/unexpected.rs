//! Finds the mistake behind a token the parser cannot continue with.
//!
//! [`foreign`](super::foreign) goes first: it recognises what is written as
//! another language would write it.

use super::ast::Span;
use super::error::SyntaxError;
use super::grammar::{can_begin_expr, is_name};
use super::lex::{BYTE_ORDER_MARK, Kind, Token};
use super::literal::decode_text;
use super::nearby::is_short;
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
        is_block.then(|| {
            let line = self
                .closing_of(open)
                .and_then(|close| self.value_between(open, close));
            SyntaxError::new(
                self.tokens[open].span(),
                blocks::block_in_braces(line.as_deref()),
            )
        })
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
            Kind::MissingExponentDigits => SyntaxError::new(
                token.span(),
                literals::number_needs_exponent(token.text(self.source)),
            ),
            // An interpolation ends at its first `}` and contains no quote, so that a
            // string is read without reading the code inside it.
            Kind::Nested => SyntaxError::new(
                token.span(),
                literals::interpolation_cannot_contain(token.text(self.source)),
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
                    && self.column(self.at) == 0
                {
                    return unclosed(self.tokens[open], self.source);
                }
                let end = self.tokens[self.at - 1].end;
                SyntaxError::new(
                    Span::new(index(end), index(end)),
                    self.with_comma(tokens::unexpected_end_of_line(self.expected)),
                )
            }
            _ => self.other(token),
        }
    }

    fn misplaced_closing(&self, token: Token) -> Option<SyntaxError> {
        if token.kind == Kind::RParen
            && self.kind(-1) == Some(Kind::LParen)
            && self.expects("an expression")
        {
            return self.empty_parentheses();
        }
        if self.is_unopened() {
            let open = match token.kind {
                Kind::RBracket => "[",
                Kind::RBrace => "{",
                _ => "(",
            };
            let message = tokens::unopened(token.text(self.source), open);
            return Some(SyntaxError::new(token.span(), message));
        }
        (self.follows_operand() && self.is_mismatched()).then(|| self.mismatched(token))
    }

    /// `()` as a value, or as the parameters of another language's lambda.
    fn empty_parentheses(&self) -> Option<SyntaxError> {
        let message = match self.kind(1) {
            Some(Kind::Arrow | Kind::FatArrow) if self.begins_argument(self.at - 1) => {
                expressions::lambda_needs_parameter()
            }
            Some(Kind::Arrow | Kind::FatArrow) => return None,
            _ => expressions::empty_parentheses(),
        };
        Some(SyntaxError::new(self.span(-1, 0), message))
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

    /// Whether the token closes another bracket than the one still open.
    fn is_mismatched(&self) -> bool {
        self.opener()
            .is_some_and(|open| partner(self.tokens[open]) != self.text(0))
    }

    /// The token closes a bracket outside the innermost one, `[f(a]`, or it
    /// was meant to be the innermost one's partner, `(a, b]`.
    fn mismatched(&self, token: Token) -> SyntaxError {
        let innermost = self.opener().unwrap_or(self.at);
        let open = self.tokens[innermost];
        let outside = Unexpected {
            at: innermost,
            ..*self
        };
        let closes_another = outside
            .opener()
            .is_some_and(|outer| partner(self.tokens[outer]) == self.text(0));
        if closes_another {
            return unclosed(open, self.source);
        }
        SyntaxError::new(
            token.span(),
            tokens::mismatched(
                open.text(self.source),
                token.text(self.source),
                partner(open),
            ),
        )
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
        let written = (self.tokens[open].kind != Kind::LBrace)
            .then(|| {
                let before = self.operand_before(self.at)?;
                let after = self.operand_from(self.at)?;
                Some(format!("{before}, {after}"))
            })
            .flatten();
        tokens::missing_comma(error, fixes::write_comma(written.as_deref()))
    }

    /// The lexer does not say why it could not read a token.
    fn unreadable(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        let message = match text.chars().next() {
            None => return self.unterminated_string(),
            Some('\'') => return self.unreadable_character(token),
            Some('0'..='9') => unreadable_number(text),
            Some(';') if self.ends_line_after(0) => tokens::semicolon_after_line(),
            Some(';') => tokens::semicolon_between_lines(),
            Some('`') => self.backtick(),
            Some('\\') if self.kind(1) == Some(Kind::Ident) => self.backslash(),
            Some('~') if self.begins_operand(1) => {
                let negated = self.negated(self.at + 1);
                tokens::tilde(fixes::write_not(negated.as_deref()))
            }
            Some(character) => tokens::unknown_character(character),
        };
        SyntaxError::new(token.span(), message)
    }

    /// A quote of a template string, or of a function between its operands.
    fn backtick(&self) -> Message {
        if !self.follows_operand() || self.text(2) != "`" {
            return tokens::backtick(fixes::write_double_quotes(self.template()));
        }
        let function = self.text(1);
        let sides = || {
            let last = self.at.checked_sub(1)?;
            let right = self.at + 3;
            Some([
                self.code(self.operand_start(last)?, last)?,
                self.code(right, self.operand_end(right)?)?,
            ])
        };
        let [left, right] = sides().unwrap_or(["a", "b"]);
        tokens::backtick(match function {
            "mod" | "rem" => fixes::write_remainder(Some(&format!("{left} % {right}"))),
            "div" => fixes::write_division(Some(&format!("{left} / {right}"))),
            "elem" => fixes::call_method(&format!("{right}.contains({left})")),
            _ if METHODS.contains(&function) && !self.defines(function) => {
                fixes::call_method(&format!("{left}.{function}({right})"))
            }
            _ => fixes::call_function(&format!("{function}({left}, {right})")),
        })
    }

    /// The text between the token, a backtick, and the next one, where a
    /// string can contain it.
    fn template(&self) -> Option<&str> {
        let start = self.token(0)?.end;
        let after = self.source.get(index(start)..)?;
        let (text, _) = after.split_once('`')?;
        (is_short(text) && !text.contains(['"', '\\'])).then_some(text)
    }

    /// `\x y -> body`.
    fn backslash(&self) -> Message {
        let first = self.at + 1;
        let end = (first..self.row_end(first))
            .find(|&at| !matches!(self.kind_at(at), Kind::Ident | Kind::Wild | Kind::Comma))
            .unwrap_or(first + 1);
        let parameters: Vec<&str> = (first..end)
            .filter(|&at| self.kind_at(at) != Kind::Comma)
            .map(|at| self.text_at(at))
            .collect();
        let body = (self.kind_at(end) == Kind::Arrow)
            .then(|| self.expression_end(end + 1))
            .flatten()
            .and_then(|last| self.translated(end + 1, last));
        tokens::backslash_before_name(&parameters.join(", "), body.as_deref())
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
            literals::several_characters(text, &escaped_for_string(text))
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
            literals::decimal_in_another_base(decimal_of(digits, "").as_deref())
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
        is_decimal.then(|| {
            let decimal = decimal_of(self.text(-2), self.text(0));
            SyntaxError::new(
                self.span(-2, 0),
                literals::decimal_in_another_base(decimal.as_deref()),
            )
        })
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
    SyntaxError::new(
        open.span(),
        tokens::unclosed(open.text(source), partner(open)),
    )
}

const fn partner(open: Token) -> &'static str {
    match open.kind {
        Kind::LBracket => "]",
        Kind::LBrace => "}",
        _ => ")",
    }
}

/// The functions other languages write between their operands that are
/// methods here.
const METHODS: [&str; 5] = ["max", "min", "pow", "compare", "concat"];

/// A character literal's text, written for between double quotes.
fn escaped_for_string(text: &str) -> String {
    let mut written = String::with_capacity(text.len());
    let mut is_escaped = false;
    let mut characters = text.chars().peekable();
    while let Some(character) = characters.next() {
        let interpolations = character == '$' && characters.peek() == Some(&'{');
        if !is_escaped && (character == '"' || interpolations) {
            written.push('\\');
        }
        is_escaped = character == '\\' && !is_escaped;
        written.push(character);
    }
    written
}

/// `1.5` for `0b1` and `1`, or `12.0` for `0x1` and `8p3`: a number in base 16
/// or 2, whose fraction can have an exponent of 2.
fn decimal_of(whole: &str, fraction: &str) -> Option<String> {
    let radix = if whole.starts_with("0x") { 16 } else { 2 };
    let (fraction, exponent) = match fraction.split_once(['p', 'P']) {
        Some((fraction, exponent)) => (fraction, exponent.parse::<i32>().ok()?),
        None => (fraction, 0),
    };
    let digits = format!("{}{fraction}", &whole[2..]);
    // An `f64` has every number of this many digits.
    if digits.len() > 12 {
        return None;
    }
    let places = i32::try_from(fraction.len()).ok()?;
    let digits = u32::try_from(u64::from_str_radix(&digits, radix).ok()?).ok()?;
    let base = if radix == 16 { 16.0 } else { 2.0 };
    let value = f64::from(digits) / f64::powi(base, places) * f64::powi(2.0, exponent);
    value.is_finite().then(|| format!("{value:?}"))
}

fn has_radix(numeral: &str) -> bool {
    numeral.starts_with("0x") || numeral.starts_with("0b")
}

fn unreadable_number(text: &str) -> Message {
    if let Some(decimal) = octal(text) {
        return literals::octal_number(&decimal);
    }
    if let Some((number, suffix)) = typed_number(text) {
        return literals::number_with_type(number, suffix);
    }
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
        return literals::number_needs_digits(prefix);
    };
    let plain = digits.replace('_', "");
    if digits.contains('_') && plain.chars().all(|c| c.is_digit(radix)) {
        return literals::number_with_underscore(&format!("{prefix}{plain}"));
    }
    literals::number_with_character(wrong)
}

/// `15` for `0o17`.
fn octal(text: &str) -> Option<String> {
    let digits = text.strip_prefix("0o")?;
    let value = u64::from_str_radix(digits, 8).ok()?;
    Some(value.to_string())
}

/// The types other languages write after a number. `f`, `L`, `u` and `n` are
/// C's and JavaScript's.
const NUMBER_TYPES: [&str; 20] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64", "f", "F", "L", "u", "U", "n",
];

/// `5` and `u8` for `5u8`, and `1.5` and `f` for `1.5f`.
fn typed_number(text: &str) -> Option<(&str, &str)> {
    NUMBER_TYPES
        .into_iter()
        .filter_map(|suffix| text.strip_suffix(suffix))
        .map(|number| (number, &text[number.len()..]))
        .find(|(number, _)| {
            let ends_in_digit = number.ends_with(|c: char| c.is_ascii_digit());
            ends_in_digit
                && number
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || byte == b'.')
        })
}

fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}
