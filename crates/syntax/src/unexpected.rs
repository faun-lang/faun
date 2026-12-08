//! Words the error for a token the parser cannot continue with.
//!
//! [`foreign`](super::foreign) goes first: it recognises what is written as
//! another language would write it.

use super::ast::Span;
use super::error::{Advised, SyntaxError};
use super::grammar::{can_begin_expr, is_name};
use super::lex::{Kind, Token};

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

    /// Reports a mistake that says more than which token was expected.
    pub(crate) fn known_mistake(&self) -> Option<SyntaxError> {
        self.unfinished_line().or_else(|| self.foreign())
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
            !last.kind.can_end_line() && !last.kind.is_opening() && last.kind != Kind::Comma;
        (begins_definition && is_unfinished).then(|| {
            SyntaxError::new(
                last.span(),
                format!("this `{}` has nothing after it", last.text(self.source)),
            )
        })
    }

    pub(crate) fn column(&self, token: usize) -> usize {
        self.source[..index(self.tokens[token].start)]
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
                SyntaxError::new(token.span(), "this decimal needs digits after its `e`")
                    .help("write the exponent: `1.0e2`")
            }
            Kind::Detached => self.detached(token),
            Kind::Apart => self.apart(token),
            Kind::Nested => nested(token.span(), token.text(self.source)),
            Kind::Bar if self.expects("an expression") => self.misplaced_lambda(token),
            Kind::Star if self.is_second_rest() => {
                SyntaxError::new(token.span(), "this list cannot contain a second `*`")
                    .help("join two lists with `concat`: `front.concat(back)`")
            }
            Kind::RParen if self.is_unopened() => unopened(token, ")", "("),
            Kind::RBracket if self.is_unopened() => unopened(token, "]", "["),
            Kind::RBrace if self.is_unopened() => unopened(token, "}", "{"),
            Kind::Eof => self.end_of_file(token),
            Kind::Newline => SyntaxError::new(
                token.span(),
                format!("expected {} before the end of the line", self.expectation()),
            ),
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
                if matches!(self.kind(1), Some(Kind::Newline | Kind::Eof)) {
                    error.help("remove it")
                } else {
                    error.help("write what follows it on the next line")
                }
            }
            Some('`') => SyntaxError::new(token.span(), "unknown character `` ` ``")
                .help("write a string in double quotes: `\"text\"`"),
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

    fn detached(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        if text == "." {
            if let Some(decimal) = self.incomplete_decimal() {
                return decimal;
            }
            if !self.follows_operand() && self.touches(0) && self.kind(1).is_some_and(is_name) {
                return self.misplaced_section();
            }
        }
        let message = if matches!(text, "." | "..") {
            format!("this `{text}` cannot have a space beside it")
        } else {
            format!("this `{text}` cannot have a space before it")
        };
        SyntaxError::new(token.span(), message).help("remove the space")
    }

    fn incomplete_decimal(&self) -> Option<SyntaxError> {
        if !self.follows_operand() && self.touches(0) && self.kind(1) == Some(Kind::Number) {
            let digits = self.text(1);
            return Some(
                SyntaxError::new(self.span(0, 1), "this decimal needs a digit before its `.`")
                    .help(format!("write `0.{digits}`")),
            );
        }
        let ends_numeral = self.touches(-1) && self.kind(-1) == Some(Kind::Number);
        let next = self.token(1)?;
        let ends_line = next.kind == Kind::Eof || self.is_first_on_line(next);
        if !ends_numeral || !ends_line && is_name(next.kind) {
            return None;
        }
        let digits = self.text(-1);
        Some(
            SyntaxError::new(self.span(-1, 0), "this decimal needs a digit after its `.`")
                .help(format!("write `{digits}.0`")),
        )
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

    fn apart(&self, token: Token) -> SyntaxError {
        let text = token.text(self.source);
        if text == "==" && self.is_first_on_line(token) && self.kind(1) == Some(Kind::Ident) {
            let name = self.text(1);
            return SyntaxError::new(
                self.span(0, 1),
                format!("`=={name}` cannot compare the whole value"),
            )
            .help(format!(
                "compare the value in a guard: `x if x == {name} then …`"
            ));
        }
        if !self.follows_operand() {
            let error = SyntaxError::new(
                token.span(),
                format!("this `{text}` cannot have a space after it"),
            );
            return error.help("remove the space");
        }
        let error = SyntaxError::new(
            token.span(),
            format!("this `{text}` has a space on only one side"),
        )
        .help(format!("write a space on both sides: `a {text} b`"));
        let in_list = self.opener().is_some_and(|open| {
            matches!(
                self.tokens[open].kind,
                Kind::LBracket | Kind::CallParen | Kind::LBrace
            )
        });
        if in_list {
            error.help(format!("write a comma before it: `a, {text}b`"))
        } else {
            error
        }
    }

    fn is_second_rest(&self) -> bool {
        let Some(open) = self.opener() else {
            return false;
        };
        let mut depth = 0_u32;
        self.tokens[open].kind == Kind::LBracket
            && self.tokens[open + 1..self.at].iter().any(|token| {
                if token.kind.is_opening() {
                    depth += 1;
                } else if token.kind.is_closing() {
                    depth = depth.saturating_sub(1);
                }
                depth == 0 && token.kind == Kind::Star
            })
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
        self.at > self.line && self.kind(-1).is_some_and(Kind::can_end_line)
    }

    pub(crate) fn begins_operand(&self, offset: isize) -> bool {
        self.kind(offset).is_some_and(can_begin_expr)
    }

    pub(crate) fn is_first_on_line(&self, token: Token) -> bool {
        self.source[..index(token.start)]
            .chars()
            .rev()
            .take_while(|&c| c != '\n')
            .all(|c| c == ' ' || c == '\t')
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

fn unreadable_numeral(span: Span, text: &str) -> SyntaxError {
    let radix = match text.get(..2) {
        Some("0x") => 16,
        Some("0b") => 2,
        _ => 10,
    };
    let (prefix, digits) = text.split_at(if radix == 10 { 0 } else { 2 });
    let mut may_have_exponent = digits.contains('.');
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
    match digits.split_once(['e', 'E']) {
        Some((whole, exponent))
            if radix == 10
                && whole.bytes().all(|byte| byte.is_ascii_digit())
                && exponent.bytes().all(|byte| byte.is_ascii_digit()) =>
        {
            let exponent = if exponent.is_empty() { "…" } else { exponent };
            error.help(format!(
                "write a decimal with a `.` before its exponent: `{whole}.0e{exponent}`"
            ))
        }
        _ => error.note(
            "a numeral is written in base 10, in base 16 after `0x`, or in base 2 after `0b`",
        ),
    }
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
