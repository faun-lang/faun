//! Words the error for a token the parser cannot continue with.
//!
//! [`foreign`](super::foreign) goes first: it recognises what is written as
//! another language would write it.

use super::ast::Span;
use super::error::SyntaxError;
use super::grammar::{can_begin_expr, is_name};
use super::lex::{BYTE_ORDER_MARK, Kind, Token};
use super::literal::decode_text;
use faun_diagnostics::diagnostic::Advised;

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
        (begins_definition && is_unfinished).then(|| {
            SyntaxError::new(
                last.span(),
                format!("this `{}` has nothing after it", last.text(self.source)),
            )
        })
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
        let error = SyntaxError::new(self.span(first, -1), "this pattern cannot begin a line")
            .note(format!(
                "a line that begins with `{}` continues the one above",
                self.text(first)
            ));
        Some(if operator.kind == Kind::Minus {
            error.help(format!(
                "group it: `({}) then …`",
                self.span(first, -1).text(self.source)
            ))
        } else {
            let compared = self.span(first + 1, -1).text(self.source);
            error.help(format!("compare in a guard: `x if x == {compared} then …`"))
        })
    }

    /// Braces around a block's lines, which are read as a record's fields.
    fn braced_block(&self) -> Option<SyntaxError> {
        let open = self.opener()?;
        let is_block = self.tokens[open].kind == Kind::LBrace
            && self.begins_body(open)
            && !self.begins_record(open + 1);
        is_block.then(|| {
            SyntaxError::new(
                self.tokens[open].span(),
                "this block needs parentheses, not braces",
            )
            .help("write its lines in parentheses: `( … )`")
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
            Kind::MissingExponentDigits => {
                SyntaxError::new(token.span(), "this numeral needs digits after its `e`")
                    .help("write the exponent: `1e2`")
            }
            Kind::Nested => nested(token.span(), token.text(self.source)),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(token),
            Kind::RParen if self.is_unopened() => unopened(token, ")", "("),
            Kind::RBracket if self.is_unopened() => unopened(token, "]", "["),
            Kind::RBrace if self.is_unopened() => unopened(token, "}", "{"),
            Kind::Eof => self.end_of_file(token),
            _ if self.ends_line_before(token) => {
                let end = self.tokens[self.at - 1].end;
                SyntaxError::new(
                    Span::new(index(end), index(end)),
                    format!("expected {} before the end of the line", self.expectation()),
                )
            }
            _ => self.other(token),
        }
    }

    fn misplaced_lambda(&self, token: Token) -> SyntaxError {
        match (self.kind(-2), self.kind(-1)) {
            (Some(Kind::CallParen | Kind::Comma), Some(Kind::Bar)) => {
                SyntaxError::new(self.span(-1, 0), "this lambda needs a parameter")
                    .help("write `_` for a parameter it does not use: `|_| …`")
            }
            (_, Some(Kind::Bar)) => self.other(token),
            _ => SyntaxError::new(token.span(), outside_call("lambda"))
                .help("pass it to a call, or define a function: `name(x) -> …`"),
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
        let message = format!("expected {} before the end of the file", self.expectation());
        SyntaxError::new(Span { start: end, end }, message)
    }

    fn other(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        let error = SyntaxError::new(
            token.span(),
            format!("expected {}, found `{text}`", self.expectation()),
        );
        let is_item_keyword = matches!(
            token.kind,
            Kind::KwPackage | Kind::KwImport | Kind::KwExport | Kind::KwExpect | Kind::KwWhere
        );
        if is_item_keyword && (self.expects("an expression") || self.expects("a name")) {
            return error.note(format!("`{text}` is a keyword, so it cannot be a name"));
        }
        match self.likely_fix() {
            Some(help) => error.help(help),
            None => error,
        }
    }

    fn expectation(&self) -> String {
        let mut expected = self.expected.to_vec();
        expected.sort_unstable();
        match expected.split_last() {
            None => "a definition".to_owned(),
            Some((one, [])) => (*one).to_owned(),
            Some((last, others)) => format!("{} or {last}", others.join(", ")),
        }
    }

    /// The lexer does not say why it could not read a token.
    fn unreadable(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        match text.chars().next() {
            None => self.unterminated_string(),
            Some('\'') => self.unreadable_character(token),
            Some('0'..='9') => unreadable_numeral(token.span(), text),
            Some(';') => {
                let error = SyntaxError::new(token.span(), "unknown character `;`");
                if self.ends_line_after(0) {
                    error.help("remove it")
                } else {
                    error.help("write what follows it on the next line")
                }
            }
            Some('`') => self.backtick(token),
            Some('~') => SyntaxError::new(token.span(), "unknown character `~`")
                .help("write `!` before the value: `!x`"),
            Some(character) if !character.is_ascii_graphic() => {
                unknown_character(token.span(), character)
            }
            Some(character) => {
                let message = format!("unknown character `{character}`");
                let error = SyntaxError::new(token.span(), message);
                if character == '\\' && self.kind(1) == Some(Kind::Ident) {
                    error.help(format!(
                        "write a lambda between bars: `|{}| …`",
                        self.text(1)
                    ))
                } else {
                    error
                }
            }
        }
    }

    /// A quote of a template string, or of a function between its operands.
    fn backtick(&self, token: Token) -> SyntaxError {
        let error = SyntaxError::new(token.span(), "unknown character `` ` ``");
        match (self.follows_operand(), self.text(1), self.text(2)) {
            (true, "mod" | "rem", "`") => error.help("write `%`: `a % b`"),
            (true, "div", "`") => error.help("write `/`: `a / b`"),
            (true, function, "`") => error.help(format!("call the function: `{function}(a, b)`")),
            _ => error.help("write a string in double quotes: `\"text\"`"),
        }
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
        SyntaxError::new(opening.span(), "this string needs a closing `\"`")
    }

    fn unreadable_character(&self, token: Token) -> SyntaxError {
        let start = token.span().start;
        let line = self.source[index(start)..]
            .lines()
            .next()
            .unwrap_or_default();
        let Some(length) = line[1..].find('\'') else {
            return SyntaxError::new(token.span(), "this character needs a closing `'`");
        };
        let text = &line[1..=length];
        let span = Span::new(index(start), index(start) + length + 2);
        if text == "\\" {
            return SyntaxError::new(token.span(), "this character needs a closing `'`")
                .note(r"`\'` is a quote, not a backslash")
                .help(r"write a backslash as `'\\'`");
        }
        if let Err(mut error) = decode_text(text) {
            error.span.start += start + 1;
            error.span.end += start + 1;
            error.late = None;
            return error;
        }
        if text.is_empty() {
            return SyntaxError::new(span, "this character is empty")
                .help("write an empty string in double quotes: `\"\"`");
        }
        let error = SyntaxError::new(span, format!("`'{text}'` is more than one character"));
        if text.contains(['"', '\\', '$']) {
            error.help("write a string in double quotes")
        } else {
            error.help(format!("write a string in double quotes: `\"{text}\"`"))
        }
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
            let digits = self.text(1);
            return Some(
                SyntaxError::new(self.span(0, 1), "this decimal needs a digit before its `.`")
                    .help(format!("write `0.{digits}`")),
            );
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
        if has_radix(digits) {
            return Some(based_decimal(self.span(-2, -1)));
        }
        Some(
            SyntaxError::new(
                self.span(-2, -1),
                "this decimal needs a digit after its `.`",
            )
            .help(format!("write `{digits}.0`")),
        )
    }

    /// `0x1.8p3`, whose digits after the point are no member.
    fn decimal_in_another_base(&self) -> Option<SyntaxError> {
        let is_decimal = self.kind(-2) == Some(Kind::Number)
            && self.kind(-1) == Some(Kind::Dot)
            && self.touches(-2)
            && self.touches(-1)
            && self.text(0).starts_with(|c: char| c.is_ascii_digit())
            && has_radix(self.text(-2));
        is_decimal.then(|| based_decimal(self.span(-2, 0)))
    }

    fn misplaced_section(&self) -> SyntaxError {
        let member = self.text(1);
        let called = if self.kind(2) == Some(Kind::CallParen) {
            format!("{member}(…)")
        } else {
            member.to_owned()
        };
        SyntaxError::new(self.span(0, 1), outside_call("section"))
            .note(format!(
                "`.{member}` is a section, short for `|x| x.{called}`"
            ))
            .help(format!("write a value before the dot: `value.{called}`"))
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

fn outside_call(what: &str) -> String {
    format!("this {what} cannot be used outside a call's arguments")
}

fn unopened(token: Token, close: &str, open: &str) -> SyntaxError {
    SyntaxError::new(
        token.span(),
        format!("this `{close}` has no opening `{open}`"),
    )
}

pub(crate) fn unclosed(open: Token, source: &str) -> SyntaxError {
    let close = match open.kind {
        Kind::LBracket => "]",
        Kind::LBrace => "}",
        _ => ")",
    };
    SyntaxError::new(
        open.span(),
        format!("this `{}` needs a closing `{close}`", open.text(source)),
    )
}

/// A character with no ASCII meaning, which may look like one that has it or
/// not be seen at all.
fn unknown_character(span: Span, character: char) -> SyntaxError {
    let code = format!("U+{:04X}", u32::from(character));
    if character.is_whitespace() {
        return SyntaxError::new(span, format!("unknown character {code}"))
            .help("write a space instead");
    }
    if character.is_control() || is_invisible(character) {
        return SyntaxError::new(span, format!("unknown character {code}")).help("remove it");
    }
    let error = SyntaxError::new(span, format!("unknown character `{character}` ({code})"));
    match character {
        '“' | '”' | '„' | '«' | '»' => error.help("write a straight quote: `\"`"),
        '‘' | '’' => error.help("write a straight quote: `'`"),
        '‐'..='―' | '−' => error.help("write a hyphen: `-`"),
        '！'..='～' => match char::from_u32(u32::from(character) - FULL_WIDTH) {
            Some(narrow) => error.help(format!("write `{narrow}`")),
            None => error,
        },
        _ if character.is_alphanumeric() => {
            error.note("a name contains only ASCII letters, digits and `_`")
        }
        _ => error,
    }
}

/// The distance from an ASCII character to its full-width form.
const FULL_WIDTH: u32 = 0xFEE0;

const fn is_invisible(character: char) -> bool {
    matches!(
        character,
        '\u{ad}'
            | '\u{34f}'
            | '\u{61c}'
            | '\u{115f}'..='\u{1160}'
            | '\u{180b}'..='\u{180e}'
            | '\u{200b}'..='\u{200f}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2060}'..='\u{206f}'
            | '\u{3164}'
            | '\u{fe00}'..='\u{fe0f}'
            | '\u{feff}'
            | '\u{ffa0}'
            | '\u{e0000}'..='\u{e0fff}'
    )
}

fn has_radix(numeral: &str) -> bool {
    numeral.starts_with("0x") || numeral.starts_with("0b")
}

fn based_decimal(span: Span) -> SyntaxError {
    SyntaxError::new(span, "this numeral cannot contain `.`")
        .help("write a decimal in base 10: `1.5`")
}

fn unreadable_numeral(span: Span, text: &str) -> SyntaxError {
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
        return SyntaxError::new(span, format!("this numeral needs digits after `{prefix}`"));
    };
    let message = format!("this numeral cannot contain `{wrong}`");
    let error = SyntaxError::new(span, message);
    let plain = digits.replace('_', "");
    if digits.contains('_') && plain.chars().all(|c| c.is_digit(radix)) {
        return error.help(format!("write the digits together: `{prefix}{plain}`"));
    }
    error.note("a numeral is written in base 10, in base 16 after `0x`, or in base 2 after `0b`")
}

fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}

/// A splice ends at its first `}` and contains no quote, so that a string
/// is read without reading the code inside it.
fn nested(span: Span, text: &str) -> SyntaxError {
    let bound = "bind the value on the line above, and splice its name: `${name}`";
    match text {
        "\"" => SyntaxError::new(span, "this splice cannot contain a string").help(bound),
        "#" => SyntaxError::new(span, "this splice cannot contain a comment")
            .help("write the comment on the line above"),
        _ => SyntaxError::new(span, format!("this splice cannot contain `{text}`")).help(bound),
    }
}
