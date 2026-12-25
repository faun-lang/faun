//! Explains lambdas that are written as in other languages, such as
//! `x => x + 1`, and lambdas that aren't an argument.

use super::Unexpected;
use crate::ast::Span;
use crate::code::Part;
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::definitions::{self, NamedFunction};
use faun_diagnostics::syntax::{blocks, expressions, fixes, foreign, tokens};

/// The words that begin a function without a name in other languages.
const FUNCTION_KEYWORDS: [&str; 5] = ["fn", "fun", "func", "function", "lambda"];

impl<'a> Unexpected<'a> {
    /// Explains `=>` in `f(x) => x + 1`, `xs.map(x => x + 1)` and
    /// `x is (A => 1)`.
    pub(super) fn fat_arrow(&self) -> Option<SyntaxError> {
        if self.kind(0) != Kind::FatArrow {
            return None;
        }
        let Some(open) = self.opener() else {
            let message = self.arrow_definition().unwrap_or_else(|| {
                let head = self.code.part(self.code.line..self.at).shown();
                let body = self.code.value_after(self.at);
                foreign::function_with_mark("=>", head.unwrap_or("f(x)"), body.as_deref())
            });
            return Some(self.here(message));
        };
        let is_arm = self.code.kind_at(open) == Kind::LParen
            && open > 0
            && self.code.kind_at(open - 1) == Kind::KwIs;
        if is_arm {
            return Some(self.arm_without_then());
        }
        Some(
            self.arrow_lambda()
                .unwrap_or_else(|| self.here(foreign::misplaced_fat_arrow())),
        )
    }

    /// Explains `f = (x) => x + 1`, whose `=>` is the token.
    fn arrow_definition(&self) -> Option<Message> {
        let name = self.code.line;
        if !matches!(self.code.kind_at(name), Kind::Ident | Kind::EffectIdent)
            || self.code.kind_at(name + 1) != Kind::Eq
        {
            return None;
        }
        let first = name + 2;
        let parameters = match self.code.kind_at(first) {
            Kind::Ident | Kind::Wild if first + 1 == self.at => self.code.text_at(first),
            Kind::LParen if self.code.closing_of(first) == Some(self.at - 1) => {
                self.code.inside(first)?.shown()?
            }
            _ => return None,
        };
        Some(definitions::parameters_after_name(NamedFunction {
            name: self.code.text_at(name),
            parameters,
            body: self.body_from(self.at + 1).as_deref(),
        }))
    }

    /// Explains `x -> …`, `(x, y) -> …` and `fn(x) -> …` as an argument. Their
    /// arrow is the token.
    pub(super) fn arrow_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let (first, parameters) = match self.code.kind_at(last) {
            Kind::Ident | Kind::Wild => (last, self.code.text_at(last)),
            Kind::RParen => {
                let open = self.code.opening_of(last)?;
                let parameters = self.code.part(open + 1..last);
                if self.code.kind_at(open) == Kind::CallParen {
                    let word = open.checked_sub(1)?;
                    if !FUNCTION_KEYWORDS.contains(&self.code.text_at(word)) {
                        return None;
                    }
                    (word, parameters.shown().unwrap_or("x"))
                } else if self.after_parameters(parameters).is_none() {
                    (open, parameters.shown()?)
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        self.code.begins_argument(first).then(|| {
            let body = self.body_from(self.at + 1);
            self.here(foreign::lambda_with_arrow(parameters, body.as_deref()))
        })
    }

    /// Returns `x + 1` for a body `x + 1`, `{ x + 1 }` or `{ return x + 1 }`,
    /// where `first` is the index of its first token.
    pub(super) fn body_from(&self, first: usize) -> Option<String> {
        if self.code.kind_at(first) != Kind::LBrace || self.begins_record(first + 1) {
            return self.code.whole_expression(first)?.translated();
        }
        let mut inside = self.code.inside(first)?;
        inside.first += usize::from(self.code.kind_at(inside.first) == Kind::KwReturn);
        inside.value()
    }

    /// Returns the first token after the parameters: the `:` of `x, y: x + y`.
    fn after_parameters(&self, part: Part<'_>) -> Option<usize> {
        (part.first..part.end).find(|&at| {
            !matches!(
                self.code.kind_at(at),
                Kind::Ident | Kind::Wild | Kind::Comma
            )
        })
    }

    /// Explains `fn(x) { x + 1 }` as an argument, whose `{` is the token.
    pub(super) fn braced_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let open = self.code.opening_of(last)?;
        let word = open.checked_sub(1)?;
        if self.kind(0) != Kind::LBrace
            || self.code.kind_at(open) != Kind::CallParen
            || !self.begins_function(word)
        {
            return None;
        }
        let body = self.body_from(self.at);
        self.function_keyword(word, self.code.part(open + 1..last), body.as_deref())
    }

    /// Explains `lambda x, y: x + y` and `fn x -> x + 1`, whose first
    /// parameter is the token.
    pub(super) fn python_lambda(&self) -> Option<SyntaxError> {
        let word = self.at.checked_sub(1)?;
        let end = self.after_parameters(self.code.row_from(self.at))?;
        if !self.begins_function(word)
            || !matches!(
                self.code.kind_at(end),
                Kind::Colon | Kind::Arrow | Kind::FatArrow
            )
        {
            return None;
        }
        let body = self.body_from(end + 1);
        self.function_keyword(word, self.code.part(self.at..end), body.as_deref())
    }

    /// Whether the token at `word` is the `fn` of an argument `fn(x) …`.
    fn begins_function(&self, word: usize) -> bool {
        FUNCTION_KEYWORDS.contains(&self.code.text_at(word)) && self.code.begins_argument(word)
    }

    fn function_keyword(
        &self,
        word: usize,
        parameters: Part<'_>,
        body: Option<&str>,
    ) -> Option<SyntaxError> {
        let fix = fixes::write_lambda(parameters.shown(), body);
        let message = foreign::unknown_keyword(self.code.text_at(word), fix);
        Some(SyntaxError::new(
            self.code.part(word..word + 1).span()?,
            message,
        ))
    }

    /// Explains a bar where an expression was expected, as in `f(|| 1)` and
    /// `x = |y| y`.
    pub(super) fn misplaced_lambda(&self) -> SyntaxError {
        if self.kind(-1) != Kind::Bar {
            return self.here(expressions::lambda_outside_call());
        }
        if self.code.begins_lambda(self.at - 1) {
            return SyntaxError::new(self.span(-1, 0), expressions::lambda_needs_parameter());
        }
        self.misplaced_token()
    }

    /// Explains `\x y -> x + y`, whose `\` is the token.
    pub(super) fn backslash(&self) -> Message {
        let first = self.at + 1;
        let end = self
            .after_parameters(self.code.row_from(first))
            .unwrap_or(first + 1);
        let parameters: Vec<&str> = (first..end)
            .filter(|&at| self.code.kind_at(at) != Kind::Comma)
            .map(|at| self.code.text_at(at))
            .collect();
        let body = (self.code.kind_at(end) == Kind::Arrow)
            .then(|| self.body_from(end + 1))
            .flatten();
        tokens::backslash_before_name(&parameters.join(", "), body.as_deref())
    }

    /// Explains `f = |x| x + n`. Outside a block this should be
    /// `f(x) -> x + n`. In a block, it should be a function outside the block
    /// with `n` as another parameter.
    pub(crate) fn function_as_value(
        &self,
        function: NamedFunction<'_>,
        parameters: Span,
        body: Span,
    ) -> Message {
        if self.opener().is_none() {
            return definitions::parameters_after_name(function);
        }
        let read = self.names_read(parameters, body);
        let calls_effect =
            (self.tokens_in(body)).any(|at| self.code.kind_at(at) == Kind::EffectIdent);
        blocks::lambda_with_name(function, &read, calls_effect)
    }

    /// Returns the names that a lambda's `body` reads from the function around
    /// it: `n` for `f = |x| x + n` in `g(n) -> …`.
    fn names_read(&self, parameters: Span, body: Span) -> Vec<&'a str> {
        let first = self.code.line + 1;
        let head_end = (first..self.at)
            .find(|&at| {
                matches!(
                    self.code.kind_at(at),
                    Kind::Arrow | Kind::Eq | Kind::KwExpect | Kind::KwIf
                )
            })
            .unwrap_or(self.at);
        // The `f` of `f = |x| …`.
        let bound = (first..self.at)
            .take_while(|&at| self.code.tokens[at].start < parameters.start)
            .filter(|&at| self.code.kind_at(at) == Kind::Eq)
            .last()
            .map_or(first, |equals| equals - 1);
        let mut read: Vec<&str> = Vec::new();
        for at in self.tokens_in(body).filter(|&at| self.is_variable(at)) {
            let name = self.code.text_at(at);
            let is_named = |at: usize| self.is_variable(at) && self.code.text_at(at) == name;
            // A name that is called, as in `h(x)`, is most likely a function
            // of the file, unless it's a parameter.
            let is_called = self.code.kind_at(at + 1) == Kind::CallParen;
            let is_bound = (first..if is_called { head_end } else { bound }).any(is_named);
            let is_parameter =
                self.tokens_in(parameters).any(is_named) || self.is_parameter_within(name, body);
            if is_bound && !is_parameter && !read.contains(&name) {
                read.push(name);
            }
        }
        read
    }

    /// Whether a lambda in `body` has a parameter `name`.
    fn is_parameter_within(&self, name: &str, body: Span) -> bool {
        self.tokens_in(body)
            .filter(|&at| self.code.begins_lambda(at))
            .any(|open| {
                (open + 1..self.code.tokens.len())
                    .take_while(|&at| self.code.kind_at(at) != Kind::Bar)
                    .any(|at| self.code.text_at(at) == name)
            })
    }

    /// Whether the token at `at` is a name, and not a member, as in `r.x`, or a
    /// field, as in `{x: 1}`.
    fn is_variable(&self, at: usize) -> bool {
        matches!(self.code.kind_at(at), Kind::Ident | Kind::EffectIdent)
            && self.code.kind_at(at - 1) != Kind::Dot
            && self.code.kind_at(at + 1) != Kind::Colon
    }

    fn tokens_in(&self, span: Span) -> impl Iterator<Item = usize> + '_ {
        let tokens = self.code.tokens;
        (self.code.line..tokens.len())
            .skip_while(move |&at| tokens[at].start < span.start)
            .take_while(move |&at| tokens[at].start < span.end)
    }
}
