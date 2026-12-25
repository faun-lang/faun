use crate::ast::Span;
use crate::code::{index, is_short};
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::literal::decode_text;
use crate::mistakes::Unexpected;
use crate::mistakes::imports::module_of_path;
use crate::mistakes::numbers::unreadable_number;
use crate::mistakes::operators::METHODS;
use crate::mistakes::records::is_field_name;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes;
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::syntax::literals;
use faun_diagnostics::syntax::tokens;

impl Unexpected<'_> {
    /// `f"text"`, `import "module"` or code against a string's closing quote.
    pub(super) fn string_mistake(&self, kind: Kind) -> Option<SyntaxError> {
        if self.touches(-1) && self.kind(-1) == Some(Kind::StrEnd) {
            let is_code = kind.is_name() || matches!(kind, Kind::Number | Kind::StrStart);
            return is_code.then(|| {
                self.unclosed_above().unwrap_or_else(|| {
                    SyntaxError::new(
                        self.span(-1, -1),
                        literals::quote_ends_string(self.string_has_open_brace()),
                    )
                })
            });
        }
        if kind != Kind::StrStart {
            return None;
        }
        let string = self
            .code
            .closing_of(self.at)
            .and_then(|close| self.code.shown(self.at, close));
        if self.kind(-1) == Some(Kind::Ident) && self.text(-1) == "f" && self.touches(-1) {
            let written = string.and_then(with_interpolations);
            return Some(SyntaxError::new(
                self.span(-1, -1),
                foreign::string_with_prefix(written.as_deref()),
            ));
        }
        if self.at == self.code.line + 1 && self.code.tokens[self.code.line].kind == Kind::KwImport
        {
            let end = self.code.closing_of(self.at).unwrap_or(self.at);
            return Some(SyntaxError::new(
                self.code.tokens[self.at]
                    .span()
                    .through(self.code.tokens[end].span()),
                foreign::import_of_string(string.and_then(module_of_path).as_deref()),
            ));
        }
        None
    }

    /// The quote that begins a string of several rows whose closing quote has
    /// code against it: the string was most likely meant to end on its first
    /// row.
    fn unclosed_above(&self) -> Option<SyntaxError> {
        let end = self.at.checked_sub(1)?;
        let start = self.code.opening_of(end)?;
        let string = self.code.span_of(start, end)?.text(self.code.source);
        string
            .contains('\n')
            .then(|| SyntaxError::new(self.code.tokens[start].span(), literals::unclosed_string()))
    }

    /// Whether the string before the token ends inside a `{` of its text.
    fn string_has_open_brace(&self) -> bool {
        let text = self
            .at
            .checked_sub(1)
            .and_then(|end| Some((self.code.opening_of(end)?, end)))
            .map_or("", |(start, end)| {
                self.code.tokens[start]
                    .span()
                    .through(self.code.tokens[end].span())
                    .text(self.code.source)
            });
        text.rfind('{') > text.rfind('}')
    }

    /// A comment's mark before the token, or at its line's start, where
    /// `--` goes on with the line above.
    pub(super) fn comment(&self) -> Option<SyntaxError> {
        let first_on_line = (self.code.line..=self.at)
            .rev()
            .find(|&at| self.code.is_first_on_line(self.code.tokens[at]))
            .and_then(|first| isize::try_from(first).ok())
            .zip(isize::try_from(self.at).ok())
            .map(|(first, at)| first - at);
        [-1, 0].into_iter().chain(first_on_line).find_map(|at| {
            let pair = self.pair(at)?;
            let begins = matches!(pair, "//" | "/*" | "--")
                && (pair != "//" || self.code.is_first_on_line(self.token(at)?));
            begins.then(|| SyntaxError::new(self.span(at, at + 1), foreign::comment_mark(pair)))
        })
    }

    /// The lexer does not say why it could not read a token.
    pub(super) fn unreadable(&self, token: Token) -> SyntaxError {
        let text = token.text(self.code.source);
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
                self.code.shown(self.code.operand_start(last)?, last)?,
                self.code.shown(right, self.code.operand_end(right)?)?,
            ])
        };
        let [left, right] = sides().unwrap_or(["a", "b"]);
        tokens::backtick(match function {
            "mod" | "rem" => fixes::write_remainder(Some(&format!("{left} % {right}"))),
            "div" => fixes::write_division(Some(&format!("{left} / {right}"))),
            "elem" => fixes::call_method(&format!("{right}.contains({left})")),
            _ if METHODS.contains(&function) && !self.code.defines(function) => {
                fixes::call_method(&format!("{left}.{function}({right})"))
            }
            _ => fixes::call_function(&format!("{function}({left}, {right})")),
        })
    }

    /// The text between the token, a backtick, and the next one, where a
    /// string can contain it.
    fn template(&self) -> Option<&str> {
        let start = self.token(0)?.end;
        let after = self.code.source.get(index(start)..)?;
        let (text, _) = after.split_once('`')?;
        (is_short(text) && !text.contains(['"', '\\'])).then_some(text)
    }

    fn unterminated_string(&self) -> SyntaxError {
        let mut ended = 0_usize;
        let opening = self.code.tokens[..self.at]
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
            .unwrap_or(self.code.tokens[self.at]);
        SyntaxError::new(opening.span(), literals::unclosed_string())
    }

    fn unreadable_character(&self, token: Token) -> SyntaxError {
        let start = token.span().start;
        let line = self.code.source[index(start)..]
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
}

/// `"text ${name}"` for `"text {name}"`, where each brace is around a name.
fn with_interpolations(string: &str) -> Option<String> {
    let mut parts = string.split('{');
    let mut written = parts.next()?.to_owned();
    for part in parts {
        let (name, _) = part.split_once('}')?;
        let is_path = !name.is_empty() && name.split('.').all(is_field_name);
        if !is_path {
            return None;
        }
        written.push_str("${");
        written.push_str(part);
    }
    Some(written)
}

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
