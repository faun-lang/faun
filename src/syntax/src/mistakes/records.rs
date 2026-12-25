//! Explains records that are written as in other languages, such as
//! `{...r, x: 1}` and `{"a": 1}`, and blocks in braces.

use super::Unexpected;
use crate::code::{Part, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::{blocks, foreign};

impl Unexpected<'_> {
    /// Explains a mistake in a record, where `open` is the index of its `{`.
    pub(super) fn record_mistake(&self, kind: Kind, open: usize) -> Option<SyntaxError> {
        let message = match kind {
            Kind::Bar => self.bar_in_braces(open)?,
            Kind::Ident if self.text(0) == "with" => self.bar_in_braces(open)?,
            Kind::Ident if self.kind(-1) == Kind::Comma => return self.field_after_copy(open),
            Kind::Eq if self.kind(-1) == Kind::Ident => {
                let value = self.code.expression_from(self.at + 1);
                let value = value.and_then(Part::translated);
                foreign::field_with_equals(self.text(-1), value.as_deref())
            }
            Kind::StrStart | Kind::Number | Kind::Char if self.expects("a name") => {
                return self.record_with_keys(open);
            }
            _ => return None,
        };
        Some(self.here(message))
    }

    /// Explains `{"a": 1}`, whose `"a"` begins at the token.
    fn record_with_keys(&self, open: usize) -> Option<SyntaxError> {
        let key = if self.kind(0) == Kind::StrStart {
            self.code.group(self.at)?
        } else {
            self.code.part(self.at..self.at + 1)
        };
        if self.code.kind_at(key.end) != Kind::Colon {
            return None;
        }
        let entries = self.entries(open);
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
        let message = foreign::record_with_keys(
            key.shown()?,
            pairs.as_deref().filter(|pairs| is_short(pairs)),
            fields.as_deref().filter(|fields| is_short(fields)),
        );
        Some(SyntaxError::new(key.span()?, message))
    }

    /// Returns the keys and the values of `{"a": 1, "b": 2}`.
    fn entries(&self, open: usize) -> Option<Vec<(&str, String)>> {
        let entries = self.code.members(open)?.into_iter().map(|entry| {
            let colon = entry.find(Kind::Colon)?;
            let key = self.code.part(entry.first..colon).shown()?;
            let value = self.code.part(colon + 1..entry.end).value()?;
            Some((key, value))
        });
        entries.collect()
    }

    /// Explains `[a, ...xs]` and `{...r, x: 1}`, whose first `.` is the token.
    pub(super) fn copy_with_dots(&self, open: usize) -> Option<SyntaxError> {
        let count = if self.kind(2) == Kind::Dot { 3 } else { 2 };
        let end = self.at + count;
        let dots = self.code.part(self.at..end).span()?;
        let written = self.copy_with_star(open, end);
        let message = foreign::copy_with_dots(&".".repeat(count), written.as_deref());
        Some(SyntaxError::new(dots, message))
    }

    /// Returns `[a, *xs]` or `{x: 1, *r}`. `copied` is the first token of `xs`
    /// or `r`.
    fn copy_with_star(&self, open: usize, copied: usize) -> Option<String> {
        if !self.code.kind_at(copied).begins_expression() {
            return None;
        }
        let copied = self.code.expression_from(copied)?;
        let name = copied.shown()?;
        let inside = self.code.inside(open)?;
        let before = self.code.part(inside.first..self.at).shown().unwrap_or("");
        let after = if copied.end == inside.end {
            None
        } else {
            Some(self.code.part(copied.end + 1..inside.end).shown()?)
        };
        // In a record, the copy is last.
        let written = if self.code.kind_at(open) == Kind::LBrace {
            let name = if self.is_in_pattern(open) { "" } else { name };
            let after = after.map_or_else(String::new, |fields| format!("{fields}, "));
            format!("{{{before} {after}*{name}}}")
        } else {
            let after = after.map_or_else(String::new, |rest| format!(", {rest}"));
            format!("[{before} *{name}{after}]")
        };
        let written = written.replace("{ ", "{").replace("[ ", "[");
        (is_short(&written) && !written.contains("..")).then_some(written)
    }

    /// Explains `{*r, x: 1}`, whose `x` is the token.
    fn field_after_copy(&self, open: usize) -> Option<SyntaxError> {
        let mut fields = self.code.part(open + 1..self.at).members();
        let copy = fields
            .pop()
            .filter(|copy| self.code.kind_at(copy.first) == Kind::Star)?;
        let copied = copy.span()?.text(self.code.source);
        let written = || {
            let inside = self.code.inside(open)?;
            fields.extend(self.code.part(self.at..inside.end).members());
            let fields = fields.into_iter().map(Part::shown);
            let mut fields = fields.collect::<Option<Vec<_>>>()?;
            fields.push(if self.is_in_pattern(open) {
                "*"
            } else {
                copied
            });
            let written = format!("{{{}}}", fields.join(", "));
            is_short(&written).then_some(written)
        };
        let message = foreign::field_after_copy(copied, written().as_deref());
        Some(SyntaxError::new(copy.span()?, message))
    }

    /// Whether the brace at `open` is in the parameters of `f({x, *}) -> …` or
    /// `|{x, *}| …`, after an `is`, or before the `=` of `{x, *} = …`. The `*`
    /// can't have a name there.
    fn is_in_pattern(&self, open: usize) -> bool {
        let before = open.saturating_sub(1);
        if self.code.kind_at(before) == Kind::KwIs || self.code.begins_lambda(before) {
            return true;
        }
        let parameters = self.code.line + 1;
        if self.code.kind_at(parameters) == Kind::CallParen
            && let Some(close) = self.code.closing_of(parameters)
            && open < close
        {
            return matches!(
                self.code.kind_at(close + 1),
                Kind::Arrow | Kind::KwIf | Kind::Eq
            );
        }
        self.code
            .closing_of(open)
            .is_some_and(|close| self.code.kind_at(close + 1) == Kind::Eq)
    }

    /// Explains `{|x| x + 1}`, `{r | x = 1}` and `{r with x = 1}`. The bar or
    /// the `with` is the token.
    fn bar_in_braces(&self, open: usize) -> Option<Message> {
        let inside = self.code.inside(open);
        let after = |first: usize| inside.map(|inside| self.code.part(first..inside.end));
        if self.kind(-1) == Kind::LBrace {
            let lambda = after(self.at).and_then(Part::shown);
            return Some(foreign::lambda_in_braces(lambda));
        }
        if self.kind(-2) != Kind::LBrace || self.kind(1) != Kind::Ident {
            return None;
        }
        let written = || {
            let fields = after(self.at + 1)?.split(Kind::Comma).into_iter();
            let fields = fields
                .map(|field| self.updated_field(field))
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            is_short(&fields).then_some(fields)
        };
        let message = foreign::update_with(self.text(0), self.text(-1), written().as_deref());
        Some(message)
    }

    /// Returns `x: 1` for `x = 1`.
    pub(super) fn updated_field(&self, field: Part<'_>) -> Option<String> {
        let mark = field.first + 1;
        if self.code.kind_at(field.first) != Kind::Ident
            || !matches!(self.code.kind_at(mark), Kind::Eq | Kind::Colon)
        {
            return None;
        }
        let value = self.code.part(mark + 1..field.end).value()?;
        Some(format!("{}: {value}", self.code.text_at(field.first)))
    }

    /// Explains `f(x) -> { x + 1 }`. The parser reads the lines in the braces
    /// as fields and stops at the first that isn't one.
    pub(super) fn braced_block(&self) -> Option<SyntaxError> {
        let open = self.opener()?;
        let is_block = self.code.kind_at(open) == Kind::LBrace
            && self.begins_body(open)
            && !self.begins_record(open + 1);
        is_block.then(|| {
            let line = self
                .code
                .inside(open)
                .filter(|inside| self.code.kind_at(inside.first) != Kind::Bar)
                .and_then(Part::value);
            let message = blocks::block_in_braces(line.as_deref());
            SyntaxError::new(self.code.tokens[open].span(), message)
        })
    }

    /// Whether the token at `at` is after an arrow, a `then`, an `else` or the
    /// bars of a lambda.
    fn begins_body(&self, at: usize) -> bool {
        if at <= self.code.line {
            return false;
        }
        let before = at - 1;
        match self.code.kind_at(before) {
            Kind::Arrow | Kind::KwThen | Kind::KwElse => true,
            Kind::Bar => (self.code.line..before)
                .rev()
                .find(|&at| self.code.kind_at(at) == Kind::Bar)
                .is_some_and(|open| {
                    self.code.begins_lambda(open)
                        || open > 0 && self.code.kind_at(open - 1) == Kind::Eq
                }),
            _ => false,
        }
    }

    /// Whether the code after a `{` is more likely a record than a block.
    pub(super) fn begins_record(&self, first: usize) -> bool {
        match self.code.kind_at(first) {
            Kind::Ident => {}
            // `{"a": 1}` and `{...r}` are records in other languages.
            Kind::RBrace | Kind::Star | Kind::Wild | Kind::StrStart | Kind::Dot | Kind::Eof => {
                return true;
            }
            // `{1: a}` is a map.
            Kind::Number | Kind::Char => return self.code.kind_at(first + 1) == Kind::Colon,
            _ => return false,
        }
        let mut after = first + 1;
        while self.code.kind_at(after) == Kind::Dot && self.code.kind_at(after + 1) == Kind::Ident {
            after += 2;
        }
        match self.code.kind_at(after) {
            Kind::Colon | Kind::Comma | Kind::RBrace | Kind::Ident | Kind::Eof => true,
            // `{r | x = 1}`
            Kind::Bar => matches!(self.code.kind_at(after + 2), Kind::Eq | Kind::Colon),
            _ => false,
        }
    }
}

/// Whether `text` can be the name of a field or a module.
pub(super) fn is_field_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Returns `key` for `"key"`, and nothing for `"two words"`.
pub(super) fn field_name(key: &str) -> Option<&str> {
    let name = key.strip_prefix('"')?.strip_suffix('"')?;
    is_field_name(name).then_some(name)
}
