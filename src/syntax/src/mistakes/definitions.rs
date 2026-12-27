//! Explains functions and signatures that are written as in other languages,
//! such as `add a b = a + b` and `f(x: Nat) -> Nat`.

use super::{Kind, Message, Part, SyntaxError, Unexpected, commas, require, suggestion};
use crate::lex::Kind::{
    Arrow, Bar, CallParen, Colon, Comma, Dot, EffectIdent, Eof, Eq, EqEq, FatArrow, Ident, KwWhere,
    LBrace, LParen, RParen, TypeIdent, Wild,
};
use faun_diagnostics::syntax::{definitions, foreign, tokens};

/// The types that other languages write before a name, as in `int x = 1`.
/// `double` isn't among them, because it's a likely name for a function.
pub(super) const C_TYPES: [&str; 7] = ["int", "float", "bool", "string", "char", "auto", "long"];

impl Unexpected<'_> {
    pub(super) fn definition_mistake(&self, kind: Kind, open: Option<usize>) -> Option<Message> {
        let line = self.line;
        let name = self.text_at(line);
        let begins_with_type = self.kind_at(line) == TypeIdent;
        let follows_name = self.at == line + 1 && self.expects("`=`");
        match kind {
            Colon if !begins_with_type => self.typed_name(open?),
            LBrace if self.expects("`->`") && self.expects("`=`") => {
                let head = self.part(line..self.at).shown();
                Some(foreign::function_in_braces(head.unwrap_or(name)))
            }
            EqEq if follows_name => {
                let value = self.value_after(self.at);
                Some(foreign::definition_with_two_equals(name, value.as_deref()))
            }
            Bar | Ident | KwWhere if self.expects("`->`") && !follows_name => self.guard(),
            Ident | Wild if follows_name && !begins_with_type => self.curried_parameters(),
            LParen | LBrace
                if open.is_none()
                    && begins_with_type
                    && (self.expects("a new line") || self.expects("`(`")) =>
            {
                let first = self.at - usize::from(self.kind(-1) == Dot);
                let mark = self.part(first..self.at + 1).span()?;
                Some(foreign::method_block_with_mark(mark.text(self.source)))
            }
            Arrow | Comma if self.expects("a new line") && open.is_none() => {
                self.ungrouped_signature()
            }
            _ => None,
        }
    }

    /// Whether the line is a signature, such as `f : Nat -> Nat`.
    fn is_signature(&self) -> bool {
        let line = self.line;
        matches!(self.kinds(line), [Ident | EffectIdent, Colon])
    }

    /// Explains the second `:` of `f(x: Nat) -> …` and of
    /// `f : (x: Nat) -> …`. Their bracket is at `open`.
    fn typed_name(&self, open: usize) -> Option<Message> {
        let line = self.line;
        let name = self.text_at(line);
        if open == line + 1 && self.kind_at(open) == CallParen {
            let signature = self
                .signature_of_head()
                .unwrap_or_else(|| format!("{name} : (…) -> …"));
            return Some(foreign::parameter_with_type(self.text(-1), &signature));
        }
        let names_parameter = self.is_signature()
            && open == line + 2
            && self.kind_at(open) == LParen
            && self.kind(-1) == Ident;
        names_parameter.then(|| self.named_types(open))
    }

    /// Explains `f : (a: A, b: B) -> C`, whose `(` is at `open`.
    fn named_types(&self, open: usize) -> Message {
        let arrow = self
            .closing_of(open)
            .map(|close| close + 1)
            .filter(|&at| matches!(self.kind_at(at), Arrow | FatArrow));
        let result = arrow.and_then(|arrow| self.rest_of_row(arrow + 1));
        let written = result.and_then(|result| {
            let arrow = self.text_at(arrow?);
            Some(format!("{} {arrow} {result}", self.parameter_types(open)?))
        });
        let name = self.text_at(self.line);
        definitions::signature_with_parameters(name, written.as_deref(), result)
    }

    /// Returns `(A, B)` for the bracket of `(a: A, b: B)`, and `A` for `(a: A)`.
    fn parameter_types(&self, open: usize) -> Option<String> {
        let parameters = self.members(open)?.into_iter();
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
        require(self.kinds(parameter.first) == [Ident, Colon] && !parameter.contains(Eq))?;
        let written = self.part(colon + 1..parameter.end).shown()?;
        require(!C_TYPES.contains(&written))?;
        Some(if written.contains("->") {
            written.to_owned()
        } else {
            written.replace('<', "(").replace('>', ")")
        })
    }

    /// Returns `f : (A, B) -> C` for `f(a: A, b: B) -> C {`, or
    /// `f : (A, B) -> …` if the result isn't written.
    fn signature_of_head(&self) -> Option<String> {
        let open = self.line + 1;
        let parameters = self.parameter_types(open)?;
        let mark = self.closing_of(open)? + 1;
        let has_result = matches!(self.kinds(mark), [Arrow | Colon, TypeIdent]);
        let result = has_result
            .then(|| self.operand_from(mark + 1))
            .flatten()
            .filter(|result| {
                self.begins_row(result.end) || matches!(self.kind_at(result.end), Eof | LBrace | Eq)
            })
            .and_then(Part::shown);
        suggestion(format!(
            "{} : {parameters} -> {}",
            self.text_at(self.line),
            result.unwrap_or("…")
        ))
    }

    /// Explains `add a b = …`, whose `a` is the token.
    fn curried_parameters(&self) -> Option<Message> {
        let end =
            (self.at..self.tokens.len()).find(|&at| !matches!(self.kind_at(at), Ident | Wild))?;
        require(matches!(self.kind_at(end), Eq | Arrow | Bar))?;
        let parameters: Vec<&str> = (self.at..end).map(|at| self.text_at(at)).collect();
        let body = self.value_after(end);
        Some(foreign::parameters_without_parentheses(
            self.text(-1),
            &parameters,
            body.as_deref(),
        ))
    }

    /// Explains `f : a -> b -> c` and `f : a, b -> c`.
    fn ungrouped_signature(&self) -> Option<Message> {
        require(self.is_signature())?;
        let row = self.row_from(self.line);
        let end = row.find(KwWhere).unwrap_or(row.end);
        let mut types: Vec<Part<'_>> = self
            .part(self.line + 2..end)
            .split(Arrow)
            .into_iter()
            .flat_map(|types| types.split(Comma))
            .collect();
        let result = types.pop()?;
        require(self.kind_at(result.first - 1) == Arrow)?;
        let written = || {
            let types = types.iter().map(|ty| self.without_group(*ty).shown());
            let types = commas(types)?;
            let name = self.text_at(self.line);
            let result = self.rest_of_row(result.first)?;
            suggestion(format!("{name} : ({types}) -> {result}"))
        };
        Some(foreign::parameter_types_without_parentheses(
            written().as_deref(),
        ))
    }

    /// Returns `A` for the parameter type `(A)`, whose parentheses do nothing.
    /// `(A, B)` is a tuple and stays as it is.
    fn without_group<'a>(&'a self, ty: Part<'a>) -> Part<'a> {
        let is_group =
            self.kind_at(ty.first) == LParen && self.closing_of(ty.first) == ty.end.checked_sub(1);
        self.inside(ty.first)
            .filter(|inside| is_group && inside.split(Comma).len() == 1)
            .unwrap_or(ty)
    }

    /// Explains a row that ends with an operator, as in `f(x) -> x +`. The
    /// parser continues with the next definition, `g(x)`, and stops at the
    /// `->` after it.
    pub(super) fn unfinished_line(&self) -> Option<SyntaxError> {
        require(matches!(self.kind(0), Colon | Eq | Arrow | CallParen))?;
        let name = if self.kind(-1) == RParen {
            (self.line..self.at)
                .rfind(|&at| self.kind_at(at).is_opening())?
                .checked_sub(1)?
        } else {
            self.at.checked_sub(1)?
        };
        let begins_definition = name > self.line
            && self.kind_at(name).is_name()
            && self.begins_row(name)
            && self.column(name) <= self.column(self.line);
        let last = self.tokens.get(name.checked_sub(1)?)?;
        let is_unfinished =
            !last.kind.ends_operand() && !last.kind.is_opening() && last.kind != Comma;
        (begins_definition && is_unfinished).then(|| {
            let message = tokens::unfinished_line(last.text(self.source));
            SyntaxError::new(last.span(), message)
        })
    }

    /// Explains `f(x) | x > 1 = 2` and `f(x) when x > 1 -> 2`, whose `|` or
    /// `when` is the token.
    pub(crate) fn guard(&self) -> Option<Message> {
        let mark = self.text(0);
        let is_mark = self.kind(0) == Bar || matches!(mark, "when" | "where");
        let open = self.line + 1;
        let follows_head = self.kind(-1) == RParen
            && self.kind_at(open) == CallParen
            && self.closing_of(open) == self.at.checked_sub(1);
        require(is_mark && follows_head && self.begins_operand(1))?;
        let written = || {
            let head = self.part(self.line..self.at).shown()?;
            let condition = self.expression_from(self.at + 1)?;
            require(matches!(self.kind_at(condition.end), Eq | Arrow))?;
            let result = self.value_after(condition.end)?;
            let condition = condition.translated()?;
            suggestion(format!("{head} if {condition} then {result}"))
        };
        Some(foreign::guard_with_mark(mark, written().as_deref()))
    }
}
