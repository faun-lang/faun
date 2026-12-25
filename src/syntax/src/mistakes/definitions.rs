//! Explains functions and signatures that are written as in other languages,
//! such as `add a b = a + b` and `f(x: Nat) -> Nat`.

use super::Unexpected;
use crate::code::{Part, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::{definitions, foreign, tokens};

/// The types that other languages write before a name, as in `int x = 1`.
/// `double` isn't among them, because it's a likely name for a function.
pub(super) const C_TYPES: [&str; 7] = ["int", "float", "bool", "string", "char", "auto", "long"];

impl Unexpected<'_> {
    pub(super) fn definition_mistake(&self, kind: Kind, open: Option<usize>) -> Option<Message> {
        let line = self.code.line;
        let name = self.code.text_at(line);
        let begins_with_type = self.code.kind_at(line) == Kind::TypeIdent;
        let follows_name = self.at == line + 1 && self.expects("`=`");
        match kind {
            Kind::Colon => self.typed_name(open?),
            Kind::LBrace if self.expects("`->`") && self.expects("`=`") => {
                let head = self.code.part(line..self.at).shown();
                Some(foreign::function_in_braces(head.unwrap_or(name)))
            }
            Kind::EqEq if follows_name => {
                let value = self.code.value_after(self.at);
                Some(foreign::definition_with_two_equals(name, value.as_deref()))
            }
            Kind::Bar | Kind::Ident | Kind::KwWhere if self.expects("`->`") => {
                self.guard().or_else(|| {
                    (follows_name && !begins_with_type)
                        .then(|| self.curried_parameters())
                        .flatten()
                })
            }
            Kind::Ident | Kind::Wild if follows_name && !begins_with_type => {
                self.curried_parameters()
            }
            Kind::LParen | Kind::LBrace
                if open.is_none()
                    && begins_with_type
                    && (self.expects("a new line") || self.expects("`(`")) =>
            {
                let first = self.at - usize::from(self.kind(-1) == Kind::Dot);
                let mark = self.code.part(first..self.at + 1).span()?;
                Some(foreign::method_block_with_mark(mark.text(self.code.source)))
            }
            Kind::Arrow | Kind::Comma if self.expects("a new line") && open.is_none() => {
                self.ungrouped_signature()
            }
            _ => None,
        }
    }

    /// Whether the line is a signature, such as `f : Nat -> Nat`.
    fn is_signature(&self) -> bool {
        let line = self.code.line;
        matches!(self.code.kind_at(line), Kind::Ident | Kind::EffectIdent)
            && self.code.kind_at(line + 1) == Kind::Colon
    }

    /// Explains the second `:` of `f(x: Nat) -> …` and of
    /// `f : (x: Nat) -> …`. Their bracket is at `open`.
    fn typed_name(&self, open: usize) -> Option<Message> {
        let line = self.code.line;
        let name = self.code.text_at(line);
        if open == line + 1 && self.code.kind_at(open) == Kind::CallParen {
            let signature = self
                .signature_of_head()
                .unwrap_or_else(|| format!("{name} : (…) -> …"));
            return Some(foreign::parameter_with_type(self.text(-1), &signature));
        }
        let names_parameter = self.is_signature()
            && open == line + 2
            && self.code.kind_at(open) == Kind::LParen
            && self.kind(-1) == Kind::Ident;
        names_parameter.then(|| self.named_types(open))
    }

    /// Explains `f : (a: A, b: B) -> C`, whose `(` is at `open`.
    fn named_types(&self, open: usize) -> Message {
        let arrow = self
            .code
            .closing_of(open)
            .map(|close| close + 1)
            .filter(|&at| matches!(self.code.kind_at(at), Kind::Arrow | Kind::FatArrow));
        let result = arrow.and_then(|arrow| self.code.rest_of_row(arrow + 1));
        let written = || {
            let arrow = self.code.text_at(arrow?);
            Some(format!(
                "{} {arrow} {}",
                self.parameter_types(open)?,
                result?
            ))
        };
        let name = self.code.text_at(self.code.line);
        definitions::signature_with_parameters(name, written().as_deref(), result)
    }

    /// Returns `(A, B)` for the bracket of `(a: A, b: B)`, and `A` for `(a: A)`.
    fn parameter_types(&self, open: usize) -> Option<String> {
        let parameters = self.code.members(open)?.into_iter();
        let types = parameters
            .map(|parameter| self.parameter_type(parameter))
            .collect::<Option<Vec<_>>>()?;
        Some(match &types[..] {
            [only] if !only.contains("->") => only.clone(),
            _ => format!("({})", types.join(", ")),
        })
    }

    /// Returns `List(Nat)` for `xs: List<Nat>`, and nothing for `x: int`.
    fn parameter_type(&self, parameter: Part<'_>) -> Option<String> {
        let colon = parameter.first + 1;
        if self.code.kind_at(parameter.first) != Kind::Ident
            || self.code.kind_at(colon) != Kind::Colon
        {
            return None;
        }
        let written = self.code.part(colon + 1..parameter.end).shown()?;
        if C_TYPES.contains(&written) {
            return None;
        }
        Some(if written.contains("->") {
            written.to_owned()
        } else {
            written.replace('<', "(").replace('>', ")")
        })
    }

    /// Returns `f : (A, B) -> C` for `f(a: A, b: B) -> C {`, or
    /// `f : (A, B) -> …` if the result isn't written.
    fn signature_of_head(&self) -> Option<String> {
        let open = self.code.line + 1;
        let parameters = self.parameter_types(open)?;
        let mark = self.code.closing_of(open)? + 1;
        let has_result = matches!(self.code.kind_at(mark), Kind::Arrow | Kind::Colon)
            && self.code.kind_at(mark + 1) == Kind::TypeIdent;
        let result = has_result
            .then(|| self.code.operand_from(mark + 1))
            .flatten()
            .filter(|result| {
                self.code.begins_row(result.end)
                    || matches!(
                        self.code.kind_at(result.end),
                        Kind::Eof | Kind::LBrace | Kind::Eq
                    )
            })
            .and_then(Part::shown);
        let written = format!(
            "{} : {parameters} -> {}",
            self.code.text_at(self.code.line),
            result.unwrap_or("…")
        );
        is_short(&written).then_some(written)
    }

    /// Explains `add a b = …`, whose `a` is the token.
    fn curried_parameters(&self) -> Option<Message> {
        let end = (self.at..self.code.tokens.len())
            .find(|&at| !matches!(self.code.kind_at(at), Kind::Ident | Kind::Wild))?;
        if !matches!(self.code.kind_at(end), Kind::Eq | Kind::Arrow | Kind::Bar) {
            return None;
        }
        let parameters: Vec<&str> = (self.at..end).map(|at| self.code.text_at(at)).collect();
        let body = self.code.value_after(end);
        Some(foreign::parameters_without_parentheses(
            self.text(-1),
            &parameters,
            body.as_deref(),
        ))
    }

    /// Explains `f : a -> b -> c` and `f : a, b -> c`.
    fn ungrouped_signature(&self) -> Option<Message> {
        if !self.is_signature() {
            return None;
        }
        let row = self.code.row_from(self.code.line);
        let end = row.find(Kind::KwWhere).unwrap_or(row.end);
        let mut types: Vec<Part<'_>> = self
            .code
            .part(self.code.line + 2..end)
            .split(Kind::Arrow)
            .into_iter()
            .flat_map(|types| types.split(Kind::Comma))
            .collect();
        let result = types.pop()?;
        if self.code.kind_at(result.first - 1) != Kind::Arrow {
            return None;
        }
        let written = || {
            let types = types.iter().map(|ty| self.without_group(*ty).shown());
            let types = types.collect::<Option<Vec<_>>>()?.join(", ");
            let name = self.code.text_at(self.code.line);
            let result = self.code.rest_of_row(result.first)?;
            let written = format!("{name} : ({types}) -> {result}");
            is_short(&written).then_some(written)
        };
        Some(foreign::parameter_types_without_parentheses(
            written().as_deref(),
        ))
    }

    /// Returns `A` for the parameter type `(A)`, whose parentheses do nothing.
    /// `(A, B)` is a tuple and stays as it is.
    fn without_group<'a>(&'a self, ty: Part<'a>) -> Part<'a> {
        let is_group = self.code.kind_at(ty.first) == Kind::LParen
            && self.code.closing_of(ty.first) == ty.end.checked_sub(1);
        self.code
            .inside(ty.first)
            .filter(|inside| is_group && inside.split(Kind::Comma).len() == 1)
            .unwrap_or(ty)
    }

    /// Explains a row that ends with an operator, as in `f(x) -> x +`. The
    /// parser continues with the next definition, `g(x)`, and stops at the
    /// `->` after it.
    pub(super) fn unfinished_line(&self) -> Option<SyntaxError> {
        if !matches!(
            self.kind(0),
            Kind::Colon | Kind::Eq | Kind::Arrow | Kind::CallParen
        ) {
            return None;
        }
        let name = if self.kind(-1) == Kind::RParen {
            (self.code.line..self.at)
                .rev()
                .find(|&at| self.code.kind_at(at).is_opening())?
                .checked_sub(1)?
        } else {
            self.at.checked_sub(1)?
        };
        let begins_definition = name > self.code.line
            && self.code.kind_at(name).is_name()
            && self.code.begins_row(name)
            && self.code.column(name) <= self.code.column(self.code.line);
        let last = self.code.tokens.get(name.checked_sub(1)?)?;
        let is_unfinished =
            !last.kind.ends_operand() && !last.kind.is_opening() && last.kind != Kind::Comma;
        (begins_definition && is_unfinished).then(|| {
            let message = tokens::unfinished_line(last.text(self.code.source));
            SyntaxError::new(last.span(), message)
        })
    }

    /// Explains `f(x) | x > 1 = 2` and `f(x) when x > 1 -> 2`, whose `|` or
    /// `when` is the token.
    pub(crate) fn guard(&self) -> Option<Message> {
        let mark = self.text(0);
        let is_mark = self.kind(0) == Kind::Bar || matches!(mark, "when" | "where");
        let open = self.code.line + 1;
        let follows_head = self.kind(-1) == Kind::RParen
            && self.code.kind_at(open) == Kind::CallParen
            && self.code.closing_of(open) == self.at.checked_sub(1);
        if !is_mark || !follows_head || !self.begins_operand(1) {
            return None;
        }
        let written = || {
            let head = self.code.part(self.code.line..self.at).shown()?;
            let condition = self.code.expression_from(self.at + 1)?;
            let has_result = matches!(self.code.kind_at(condition.end), Kind::Eq | Kind::Arrow);
            let result = has_result
                .then(|| self.code.value_after(condition.end))
                .flatten()?;
            let condition = condition.translated()?;
            let written = format!("{head} if {condition} then {result}");
            is_short(&written).then_some(written)
        };
        Some(foreign::guard_with_mark(mark, written().as_deref()))
    }
}
