use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign;

/// What other languages call to write a line.
const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

impl Unexpected<'_> {
    pub(super) fn value_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let open_kind = open.map(|open| self.code.tokens[open].kind);
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        if open_kind == Some(Kind::LBrace)
            && let Some(error) = self.record_mistake(kind, open?)
        {
            return Some(error);
        }
        match kind {
            Kind::LBracket if self.follows_operand() && self.touches(-1) => {
                Some(self.index_in_brackets())
            }
            Kind::Arrow if open_kind == Some(Kind::CallParen) => self.arrow_lambda(),
            Kind::Eq
                if open_kind == Some(Kind::CallParen)
                    && self.name_bound_in_lambda(self.at).is_some() =>
            {
                self.binding_in_lambda().map(here)
            }
            Kind::Eq | Kind::Colon if open_kind == Some(Kind::CallParen) => {
                self.named_argument(open?)
            }
            Kind::Plus | Kind::Amp if !self.follows_operand() && self.begins_operand(1) => {
                Some(here(self.sign_without_value()))
            }
            // In a block the record is a line of its own, which the types report.
            Kind::LBrace
                if self.kind(-1) == Some(Kind::TypeIdent) && open_kind != Some(Kind::LParen) =>
            {
                Some(self.tag_with_record())
            }
            Kind::LBrace => self.braced_lambda(),
            Kind::Number | Kind::Decimal if self.kind(-1) == Some(Kind::Dot) => {
                self.tuple_position()
            }
            Kind::Dot if self.kind(1) == Some(Kind::Dot) && self.expects("`*`") => {
                self.copy_with_dots(open?)
            }
            Kind::LParen => self.spaced_call().map(here),
            _ => self.python_lambda().or_else(|| self.spaced_argument()),
        }
    }

    /// `&x` or `&mut x`, whose sign is the token.
    fn sign_without_value(&self) -> Message {
        let operand = self.at + 1 + usize::from(self.text(1) == "mut");
        foreign::sign_without_value(self.text(0), self.code.operand_from(operand))
    }

    /// `Circle {r: 1}`, whose `{` is the token.
    fn tag_with_record(&self) -> SyntaxError {
        let tag = self.text(-1);
        let record = self
            .code
            .closing_of(self.at)
            .and_then(|close| self.code.shown(self.at, close))
            .unwrap_or("{…}");
        SyntaxError::new(
            self.span(-1, -1),
            foreign::call_without_parentheses(&format!("{tag}({record})")),
        )
    }

    /// `f(name: a)` or `f(name = a)`, whose bracket is at `open`.
    fn named_argument(&self, open: usize) -> Option<SyntaxError> {
        let name = self.at.checked_sub(1)?;
        let is_argument = self.code.kind_at(name) == Kind::Ident && self.code.begins_argument(name);
        // A clause's parameters, a signature or a type's definition.
        let is_declared = open == self.code.line + 1
            || self.code.tokens[self.code.line].kind == Kind::TypeIdent
            || self.code.kind_at(self.code.line + 1) == Kind::Colon;
        if !is_argument || is_declared {
            return None;
        }
        let called = open.checked_sub(1)?;
        if self.code.kind_at(called) == Kind::TypeIdent
            && self.takes_record(self.code.text_at(called))
        {
            let call = self.code.inside(open).map(|fields| {
                let fields = fields.replace(" = ", ": ");
                format!("{}({{{fields}}})", self.code.text_at(called))
            });
            return Some(SyntaxError::new(
                self.span(-1, 0),
                foreign::named_field_of_tag(self.text(-1), call.as_deref()),
            ));
        }
        let written = || {
            let close = self.code.closing_of(open)?;
            let values = self
                .code
                .split(open + 1, close, Kind::Comma)
                .into_iter()
                .filter(|&(first, end)| first < end)
                .map(|(first, end)| {
                    let is_named = self.code.kind_at(first) == Kind::Ident
                        && matches!(self.code.kind_at(first + 1), Kind::Eq | Kind::Colon);
                    self.code.shown(first + 2 * usize::from(is_named), end - 1)
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            let called = self
                .code
                .shown(self.code.operand_start(open.checked_sub(1)?)?, open - 1)?;
            let written = format!("{called}({values})");
            is_short(&written).then_some(written)
        };
        Some(SyntaxError::new(
            self.span(-1, 0),
            foreign::named_argument(self.text(-1), written().as_deref()),
        ))
    }

    /// Whether the file writes `Tag({…` somewhere, as its type does.
    fn takes_record(&self, tag: &str) -> bool {
        self.code.tokens.windows(3).any(|written| {
            written[0].text(self.code.source) == tag
                && written[1].kind == Kind::CallParen
                && written[2].kind == Kind::LBrace
        })
    }

    /// `f (x)`.
    fn spaced_call(&self) -> Option<Message> {
        let follows_name = self.kind(-1).is_some_and(Kind::is_name) && !self.ends_line_after(-1);
        let arguments = self
            .code
            .closing_of(self.at)
            .and_then(|close| self.code.shown(self.at, close));
        let written = arguments.map(|arguments| format!("{}{arguments}", self.text(-1)));
        follows_name.then(|| foreign::space_before_parenthesis(written.as_deref(), self.text(-1)))
    }

    /// `f x y`, where `y` ends the line.
    fn spaced_argument(&self) -> Option<SyntaxError> {
        // An infix word or `x as T` is no call.
        if !matches!(self.kind(-1), Some(Kind::Ident | Kind::EffectIdent))
            || !self.expects("a new line")
            || matches!(self.text(0), "as" | "xor")
        {
            return None;
        }
        let function = self.text(-1);
        let arguments = match self.kind(0)? {
            Kind::StrStart => vec![self.whole_string()?],
            _ => self.names_to_line_end()?,
        };
        if self.kind(0) == Some(Kind::StrStart) && self.touches(-1) {
            return None;
        }
        let start = self.member_chain()?;
        // Between two members of a tuple, a comma is as likely missing.
        if self.expects("`,`") && !self.code.is_first_on_line(self.code.tokens[start]) {
            return None;
        }
        let arguments = arguments.join(", ");
        if start + 1 == self.at && PRINTERS.contains(&function) {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::print_without_parentheses(&arguments),
            ));
        }
        let function = self.code.shown(start, self.at - 1)?;
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::call_without_parentheses(&format!("{function}({arguments})")),
        ))
    }

    /// The names and numerals from the token to the end of its line, or to a
    /// `)`, where nothing else is there.
    fn names_to_line_end(&self) -> Option<Vec<&str>> {
        let row = self.code.tokens[self.at..].iter().take_while(|token| {
            !matches!(token.kind, Kind::Eof | Kind::RParen) && !self.code.is_first_on_line(**token)
        });
        let names = row
            .map(|token| {
                matches!(token.kind, Kind::Ident | Kind::Number)
                    .then(|| token.text(self.code.source))
            })
            .collect::<Option<Vec<_>>>()?;
        (!names.is_empty()).then_some(names)
    }

    /// The string that begins at the token, where it is short and ends its
    /// line.
    fn whole_string(&self) -> Option<&str> {
        let length = self.code.tokens[self.at..]
            .iter()
            .position(|token| token.kind == Kind::StrEnd)
            .and_then(|length| isize::try_from(length).ok())?;
        let text = self.span(0, length).text(self.code.source);
        (self.ends_line_after(length) && !text.contains('\n') && text.len() <= 40).then_some(text)
    }

    /// The first token of the chain of names, `a.b.c`, before the token.
    fn member_chain(&self) -> Option<usize> {
        let mut start = self.at.checked_sub(1)?;
        while start >= self.code.line + 2
            && self.code.tokens[start - 1].kind == Kind::Dot
            && matches!(
                self.code.tokens[start - 2].kind,
                Kind::Ident | Kind::TypeIdent
            )
        {
            start -= 2;
        }
        (start == self.code.line || self.code.tokens[start - 1].kind != Kind::Dot).then_some(start)
    }
}
