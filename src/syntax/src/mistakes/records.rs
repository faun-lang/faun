use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    pub(super) fn record_mistake(&self, kind: Kind, open: usize) -> Option<SyntaxError> {
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        match kind {
            Kind::Bar => self.bar_in_braces().map(here),
            Kind::Ident if self.text(0) == "with" => self.bar_in_braces().map(here),
            Kind::Ident if self.kind(-1) == Some(Kind::Comma) => self.field_after_copy(open),
            Kind::Eq if self.kind(-1) == Some(Kind::Ident) => Some(here(self.field_with_equals())),
            Kind::StrStart | Kind::Number | Kind::Char if self.is_key() => {
                self.record_with_keys(open)
            }
            _ => None,
        }
    }

    fn field_with_equals(&self) -> Message {
        let value = self
            .code
            .expression_end(self.at + 1)
            .and_then(|last| self.code.translated(self.at + 1, last));
        foreign::field_with_equals(self.text(-1), value.as_deref())
    }

    fn is_key(&self) -> bool {
        self.expects("a name")
            && self
                .key_end()
                .is_some_and(|end| self.code.kind_at(end + 1) == Kind::Colon)
    }

    /// The last token of the key that begins at the token.
    fn key_end(&self) -> Option<usize> {
        match self.kind(0)? {
            Kind::StrStart => self.code.closing_of(self.at),
            _ => Some(self.at),
        }
    }

    /// `{"a": 1}`, whose brace is at `open`.
    fn record_with_keys(&self, open: usize) -> Option<SyntaxError> {
        let entries = || {
            let close = self.code.closing_of(open)?;
            let entries = self
                .code
                .split(open + 1, close, Kind::Comma)
                .into_iter()
                .filter(|&(first, end)| first < end)
                .map(|(first, end)| {
                    let colon = (first..end).find(|&at| self.code.kind_at(at) == Kind::Colon)?;
                    Some((
                        self.code.shown(first, colon.checked_sub(1)?)?,
                        self.code.value_between(colon, end)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(entries)
        };
        let entries = entries();
        let pairs = entries.as_ref().map(|entries| {
            let pairs = entries
                .iter()
                .map(|(key, value)| format!("({key}, {value})"));
            pairs.collect::<Vec<_>>().join(", ")
        });
        let fields = entries.as_ref().and_then(|entries| {
            let fields = entries
                .iter()
                .map(|(key, value)| Some(format!("{}: {value}", field_name(key)?)));
            Some(fields.collect::<Option<Vec<_>>>()?.join(", "))
        });
        let shown = |code: &Option<String>| code.clone().filter(|code| is_short(code));
        let key = self.key_end()?;
        Some(SyntaxError::new(
            self.code.tokens[self.at]
                .span()
                .through(self.code.tokens[key].span()),
            foreign::record_with_keys(
                self.code.shown(self.at, key)?,
                shown(&pairs).as_deref(),
                shown(&fields).as_deref(),
            ),
        ))
    }

    /// `[…, ...xs]` or `{...record, x: 1}`, whose first `.` is the token.
    pub(super) fn copy_with_dots(&self, open: usize) -> Option<SyntaxError> {
        let dots = 2 + usize::from(self.kind(2) == Some(Kind::Dot));
        let copied = self.at + dots;
        let end = self
            .code
            .expression_end(copied)
            .filter(|_| self.begins_operand(isize::try_from(dots).unwrap_or(2)));
        let written = || {
            let copied = self.code.shown(copied, end?)?;
            let close = self.code.closing_of(open)?;
            let before = self
                .code
                .shown(open + 1, self.at.checked_sub(1)?)
                .unwrap_or("");
            let after = if end? + 1 == close {
                None
            } else {
                Some(self.code.shown(end? + 2, close - 1)?)
            };
            // What a record pattern does not name has no name of its own.
            let copied = if self.code.kind_at(open) == Kind::LBrace && self.is_in_pattern(open) {
                ""
            } else {
                copied
            };
            // A record's copy is last, and wins over no field before it.
            let written = if self.code.kind_at(open) == Kind::LBrace {
                let after = after.map_or_else(String::new, |fields| format!("{fields}, "));
                format!("{{{before} {after}*{copied}}}")
            } else {
                let after = after.map_or_else(String::new, |rest| format!(", {rest}"));
                format!("[{before} *{copied}{after}]")
            };
            let written = written.replace("{ ", "{").replace("[ ", "[");
            (is_short(&written) && !written.contains("..")).then_some(written)
        };
        Some(SyntaxError::new(
            self.span(0, isize::try_from(dots - 1).ok()?),
            foreign::copy_with_dots(&".".repeat(dots), written().as_deref()),
        ))
    }

    /// `{*record, x: 1}`, whose `x` is the token.
    fn field_after_copy(&self, open: usize) -> Option<SyntaxError> {
        let fields = |from: usize, to: usize| {
            self.code
                .split(from, to, Kind::Comma)
                .into_iter()
                .filter(|(first, end)| first < end)
        };
        let (star, end) = fields(open + 1, self.at).next_back()?;
        if self.code.kind_at(star) != Kind::Star {
            return None;
        }
        let copied = self.code.span_of(star, end - 1)?;
        let written = || {
            let others = fields(open + 1, star).chain(fields(self.at, self.code.closing_of(open)?));
            let mut written = others
                .map(|(first, end)| self.code.shown(first, end - 1))
                .collect::<Option<Vec<_>>>()?;
            // What a record pattern does not name has no name of its own.
            written.push(if self.is_in_pattern(open) {
                "*"
            } else {
                copied.text(self.code.source)
            });
            let written = format!("{{{}}}", written.join(", "));
            is_short(&written).then_some(written)
        };
        let message =
            foreign::field_after_copy(copied.text(self.code.source), written().as_deref());
        Some(SyntaxError::new(copied, message))
    }

    /// Whether the brackets at `open` are in a clause's parameters or bound by
    /// `=`.
    fn is_in_pattern(&self, open: usize) -> bool {
        let head_ends = |last: usize| {
            matches!(
                self.code.kind_at(last + 1),
                Kind::Arrow | Kind::KwIf | Kind::Eq
            )
        };
        let parameters = self.code.line + 1;
        if self.code.kind_at(parameters) == Kind::CallParen
            && let Some(close) = self.code.closing_of(parameters)
            && open < close
        {
            return head_ends(close);
        }
        self.code
            .closing_of(open)
            .is_some_and(|close| self.code.kind_at(close + 1) == Kind::Eq)
    }

    /// `{ |x| … }` and `{ record | field = … }`.
    fn bar_in_braces(&self) -> Option<Message> {
        let close = self.opener().and_then(|open| self.code.closing_of(open));
        if self.kind(-1) == Some(Kind::LBrace) {
            let lambda = close.and_then(|close| self.code.shown(self.at, close - 1));
            return Some(foreign::lambda_in_braces(lambda));
        }
        let updates = self.kind(-2) == Some(Kind::LBrace) && self.kind(1) == Some(Kind::Ident);
        let fields = || {
            let fields = self
                .code
                .split(self.at + 1, close?, Kind::Comma)
                .into_iter()
                .map(|(field, end)| {
                    let is_field = self.code.kind_at(field) == Kind::Ident
                        && matches!(self.code.kind_at(field + 1), Kind::Eq | Kind::Colon);
                    let value = self.code.value_between(field + 1, end)?;
                    is_field.then(|| format!("{}: {value}", self.code.text_at(field)))
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            is_short(&fields).then_some(fields)
        };
        updates.then(|| foreign::update_with(self.text(0), self.text(-1), fields().as_deref()))
    }

    /// Braces around a block's lines, which are read as a record's fields.
    pub(super) fn braced_block(&self) -> Option<SyntaxError> {
        let open = self.opener()?;
        let is_block = self.code.tokens[open].kind == Kind::LBrace
            && self.begins_body(open)
            && !self.begins_record(open + 1);
        is_block.then(|| {
            let line = self
                .code
                .closing_of(open)
                .and_then(|close| self.code.value_between(open, close));
            SyntaxError::new(
                self.code.tokens[open].span(),
                blocks::block_in_braces(line.as_deref()),
            )
        })
    }

    /// Whether what is at `at` is the body of a function or a lambda, or what
    /// a condition chooses.
    fn begins_body(&self, at: usize) -> bool {
        let Some(before) = at.checked_sub(1).filter(|&before| before >= self.code.line) else {
            return false;
        };
        match self.code.tokens[before].kind {
            Kind::Arrow | Kind::KwThen | Kind::KwElse => true,
            Kind::Bar => (self.code.line..before)
                .rev()
                .find(|&at| self.code.tokens[at].kind == Kind::Bar)
                .and_then(|open| self.code.tokens.get(open.checked_sub(1)?))
                .is_some_and(|before| {
                    matches!(before.kind, Kind::CallParen | Kind::Comma | Kind::Eq)
                }),
            _ => false,
        }
    }

    /// Whether the tokens after a `{` are more likely fields than lines.
    fn begins_record(&self, first: usize) -> bool {
        let kind = |at: usize| {
            self.code
                .tokens
                .get(at)
                .map_or(Kind::Eof, |token| token.kind)
        };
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
}

pub(super) fn is_field_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// `key` for `"key"`, where a field could have the name.
pub(crate) fn field_name(key: &str) -> Option<&str> {
    let name = key.strip_prefix('"')?.strip_suffix('"')?;
    is_field_name(name).then_some(name)
}
