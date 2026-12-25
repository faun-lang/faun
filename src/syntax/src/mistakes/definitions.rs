use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::definitions;
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::syntax::tokens;

/// The types that C and its descendants write before a name, except `double`,
/// which is as likely a function.
pub(super) const C_TYPES: [&str; 7] = ["int", "float", "bool", "string", "char", "auto", "long"];

impl Unexpected<'_> {
    pub(super) fn definition_mistake(&self, kind: Kind, open: Option<usize>) -> Option<Message> {
        let first = self.code.tokens[self.code.line];
        let name = first.text(self.code.source);
        let follows_name = self.at == self.code.line + 1 && self.expects("`=`");
        match kind {
            Kind::Colon => self.typed_name(open?),
            Kind::LBrace if self.expects("`->`") && self.expects("`=`") => {
                let head = self.at.checked_sub(1);
                let head = head.and_then(|last| self.code.shown(self.code.line, last));
                Some(foreign::function_in_braces(head.unwrap_or(name)))
            }
            Kind::Bar | Kind::Ident | Kind::KwWhere if self.expects("`->`") => self
                .guard()
                .or_else(|| self.curried_after(first.kind, follows_name)),
            Kind::EqEq if follows_name => Some(foreign::definition_with_two_equals(
                name,
                self.code.value_after(self.at).as_deref(),
            )),
            Kind::Ident | Kind::Wild => self.curried_after(first.kind, follows_name),
            Kind::LParen | Kind::LBrace
                if open.is_none()
                    && first.kind == Kind::TypeIdent
                    && (self.expects("a new line") || self.expects("`(`")) =>
            {
                let is_after_dot = self.kind(-1) == Some(Kind::Dot);
                let found = if is_after_dot { -1 } else { 0 };
                let found = self.span(found, 0).text(self.code.source);
                Some(foreign::method_block_with_mark(found))
            }
            Kind::Arrow | Kind::Comma if self.expects("a new line") && open.is_none() => {
                self.ungrouped_signature()
            }
            _ => None,
        }
    }

    fn curried_after(&self, first: Kind, follows_name: bool) -> Option<Message> {
        (follows_name && first != Kind::TypeIdent)
            .then(|| self.curried_parameters())
            .flatten()
    }

    /// `List(Nat)` for `xs: List<Nat>`.
    fn typed_parameter(&self, first: usize, end: usize) -> Option<String> {
        if self.code.kind_at(first) != Kind::Ident || self.code.kind_at(first + 1) != Kind::Colon {
            return None;
        }
        let written = self.code.shown(first + 2, end.checked_sub(1)?)?;
        if C_TYPES.contains(&written) {
            return None;
        }
        Some(if written.contains("->") {
            written.to_owned()
        } else {
            written.replace('<', "(").replace('>', ")")
        })
    }

    /// `a: A` in the head of a function, or in its signature, whose bracket is
    /// at `open`.
    fn typed_name(&self, open: usize) -> Option<Message> {
        let name = self.code.text_at(self.code.line);
        let first = self.code.line + 1;
        if open == first && self.code.kind_at(first) == Kind::CallParen {
            let signature = self
                .written_signature()
                .unwrap_or_else(|| format!("{name} : (…) -> …"));
            return Some(foreign::parameter_with_type(self.text(-1), &signature));
        }
        let is_signature = matches!(
            self.code.kind_at(self.code.line),
            Kind::Ident | Kind::EffectIdent
        ) && self.code.kind_at(first) == Kind::Colon
            && self.code.kind_at(open) == Kind::LParen;
        (is_signature && open == first + 1 && self.kind(-1) == Some(Kind::Ident))
            .then(|| self.named_types(open))
    }

    /// `f : (a: A, b: B) -> C`, whose `(` is at `open`.
    fn named_types(&self, open: usize) -> Message {
        let arrow = self
            .code
            .closing_of(open)
            .map(|close| close + 1)
            .filter(|&at| matches!(self.code.kind_at(at), Kind::Arrow | Kind::FatArrow));
        let result = arrow.and_then(|arrow| self.code.rest_of_row(arrow + 1));
        let types = || {
            let parameters = self.typed_parameters(open)?;
            Some(format!(
                "{parameters} {} {}",
                self.code.text_at(arrow?),
                result?
            ))
        };
        definitions::signature_with_parameters(
            self.code.text_at(self.code.line),
            types().as_deref(),
            result,
        )
    }

    /// `(A, B)` for `(a: A, b: B)`, which begins at `open`.
    pub(crate) fn typed_parameters(&self, open: usize) -> Option<String> {
        let types = self
            .code
            .split(open + 1, self.code.closing_of(open)?, Kind::Comma)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| self.typed_parameter(first, end))
            .collect::<Option<Vec<_>>>()?;
        Some(match &types[..] {
            [only] if !only.contains("->") => only.clone(),
            _ => format!("({})", types.join(", ")),
        })
    }

    /// `f : (A, B) -> C` for `f(a: A, b: B) -> C {`, or with `…` for a result
    /// that is not written.
    fn written_signature(&self) -> Option<String> {
        let open = self.code.line + 1;
        let close = self.code.closing_of(open)?;
        let grouped = self.typed_parameters(open)?;
        let row_end = self.code.row_end(close);
        let is_result = matches!(self.code.kind_at(close + 1), Kind::Arrow | Kind::Colon)
            && self.code.kind_at(close + 2) == Kind::TypeIdent;
        let result = is_result
            .then(|| self.code.operand_end(close + 2))
            .flatten()
            .filter(|&last| {
                last + 1 == row_end
                    || matches!(self.code.kind_at(last + 1), Kind::LBrace | Kind::Eq)
            })
            .and_then(|last| self.code.shown(close + 2, last));
        let written = format!(
            "{} : {grouped} -> {}",
            self.code.text_at(self.code.line),
            result.unwrap_or("…")
        );
        is_short(&written).then_some(written)
    }

    /// `add a b = …`.
    fn curried_parameters(&self) -> Option<Message> {
        let parameters: Vec<&str> = self.code.tokens[self.at..]
            .iter()
            .take_while(|token| matches!(token.kind, Kind::Ident | Kind::Wild))
            .map(|token| token.text(self.code.source))
            .collect();
        let after = self.at + parameters.len();
        matches!(self.code.kind_at(after), Kind::Eq | Kind::Arrow | Kind::Bar).then(|| {
            foreign::parameters_without_parentheses(
                self.text(-1),
                &parameters,
                self.code.value_after(after).as_deref(),
            )
        })
    }

    /// `f : (a, b) -> c` for a signature written `f : a -> b -> c` or
    /// `f : a, b -> c`.
    fn ungrouped_signature(&self) -> Option<Message> {
        if self.code.kind_at(self.code.line + 1) != Kind::Colon
            || !matches!(
                self.code.kind_at(self.code.line),
                Kind::Ident | Kind::EffectIdent
            )
        {
            return None;
        }
        let first = self.code.line + 2;
        let row_end = self.code.row_end(self.code.line);
        let end = (first..row_end)
            .find(|&at| self.code.kind_at(at) == Kind::KwWhere)
            .unwrap_or(row_end);
        let mut parts: Vec<(usize, usize)> = self
            .code
            .split(first, end, Kind::Arrow)
            .into_iter()
            .flat_map(|(first, end)| self.code.split(first, end, Kind::Comma))
            .collect();
        let has_arrow = (first..end).any(|at| self.code.kind_at(at) == Kind::Arrow);
        let result = parts.pop()?;
        if !has_arrow || self.code.kind_at(result.0.checked_sub(1)?) != Kind::Arrow {
            return None;
        }
        let written = || {
            let types = parts
                .iter()
                .map(|&(first, end)| self.parameter_type(first, end))
                .collect::<Option<Vec<_>>>()?;
            let written = format!(
                "{} : ({}) -> {}",
                self.code.text_at(self.code.line),
                types.join(", "),
                self.code.rest_of_row(result.0)?
            );
            is_short(&written).then_some(written)
        };
        Some(foreign::parameter_types_without_parentheses(
            written().as_deref(),
        ))
    }

    /// A type, without parentheses that only group it.
    fn parameter_type(&self, first: usize, end: usize) -> Option<&str> {
        let last = end.checked_sub(1)?;
        let is_grouped = self.code.kind_at(first) == Kind::LParen
            && self.code.closing_of(first) == Some(last)
            && self.code.split(first + 1, last, Kind::Comma).len() == 1;
        if is_grouped {
            self.code.shown(first + 1, last - 1)
        } else {
            self.code.shown(first, last)
        }
    }

    /// An operator at a line's end continues it with the next line, which
    /// fails only after the next definition's name.
    pub(super) fn unfinished_line(&self) -> Option<SyntaxError> {
        if !matches!(
            self.kind(0),
            Some(Kind::Colon | Kind::Eq | Kind::Arrow | Kind::CallParen)
        ) {
            return None;
        }
        let name = match self.kind(-1)? {
            Kind::RParen => (self.code.line..self.at)
                .rev()
                .find(|&at| self.code.tokens[at].kind.is_opening())?
                .checked_sub(1)?,
            _ => self.at.checked_sub(1)?,
        };
        let last = *self.code.tokens.get(name.checked_sub(1)?)?;
        let begins_definition = name > self.code.line
            && self.code.tokens[name].kind.is_name()
            && self.code.is_first_on_line(self.code.tokens[name])
            && self.code.column(name) <= self.code.column(self.code.line);
        let is_unfinished =
            !last.kind.ends_operand() && !last.kind.is_opening() && last.kind != Kind::Comma;
        (begins_definition && is_unfinished).then(|| {
            SyntaxError::new(
                last.span(),
                tokens::unfinished_line(last.text(self.code.source)),
            )
        })
    }

    /// `f(x) | condition = result` and `f(x) when condition -> result`, whose
    /// mark is the token.
    pub(crate) fn guard(&self) -> Option<Message> {
        let mark = self.text(0);
        let is_mark = self.kind(0) == Some(Kind::Bar) || matches!(mark, "when" | "where");
        let follows_head = self.kind(-1) == Some(Kind::RParen)
            && self.code.kind_at(self.code.line + 1) == Kind::CallParen
            && self.code.closing_of(self.code.line + 1) == self.at.checked_sub(1);
        if !is_mark || !follows_head || !self.begins_operand(1) {
            return None;
        }
        let written = || {
            let last = self.code.expression_end(self.at + 1)?;
            let condition = self.code.translated(self.at + 1, last)?;
            let result = matches!(self.code.kind_at(last + 1), Kind::Eq | Kind::Arrow)
                .then(|| self.code.value_after(last + 1))
                .flatten()?;
            let head = self.code.shown(self.code.line, self.at - 1)?;
            let written = format!("{head} if {condition} then {result}");
            is_short(&written).then_some(written)
        };
        Some(foreign::guard_with_mark(mark, written().as_deref()))
    }
}
