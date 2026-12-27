//! Explains lambdas that are written as in other languages, such as
//! `x => x + 1`, and lambdas that aren't an argument.

use super::{Message, Part, Span, SyntaxError, Unexpected, require};
use crate::lex::Kind::{
    Arrow, Bar, CallParen, Colon, Comma, Dot, EffectIdent, Eq, FatArrow, Ident, KwExpect, KwIf,
    KwIs, KwReturn, LBrace, LParen, RParen, Wild,
};
use faun_diagnostics::syntax::definitions::{self, NamedFunction};
use faun_diagnostics::syntax::{blocks, expressions, fixes, foreign, tokens};

/// The words that begin a function without a name in other languages.
const FUNCTION_KEYWORDS: [&str; 5] = ["fn", "fun", "func", "function", "lambda"];

impl<'a> Unexpected<'a> {
    /// Explains `=>` in `f(x) => x + 1`, `xs.map(x => x + 1)` and
    /// `x is (A => 1)`.
    pub(super) fn fat_arrow(&self) -> Option<SyntaxError> {
        require(self.kind(0) == FatArrow)?;
        let Some(open) = self.opener() else {
            let message = self.arrow_definition().unwrap_or_else(|| {
                let head = self.part(self.line..self.at).shown();
                let body = self.value_after(self.at);
                foreign::function_with_mark("=>", head.unwrap_or("f(x)"), body.as_deref())
            });
            return Some(self.here(message));
        };
        let is_arm = self.kind_at(open) == LParen && open > 0 && self.kind_at(open - 1) == KwIs;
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
        let name = self.line;
        require(matches!(self.kinds(name), [Ident | EffectIdent, Eq]))?;
        let first = name + 2;
        let parameters = match self.kind_at(first) {
            Ident | Wild if first + 1 == self.at => self.text_at(first),
            LParen if self.closing_of(first) == Some(self.at - 1) => self.inside(first)?.shown()?,
            _ => return None,
        };
        Some(definitions::parameters_after_name(NamedFunction {
            name: self.text_at(name),
            parameters,
            body: self.body_from(self.at + 1).as_deref(),
        }))
    }

    /// Explains `x -> …`, `(x, y) -> …` and `fn(x) -> …` as an argument. Their
    /// arrow is the token.
    pub(super) fn arrow_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let (first, parameters) = match self.kind_at(last) {
            Ident | Wild => (last, self.text_at(last)),
            RParen => {
                let open = self.opening_of(last)?;
                let parameters = self.part(open + 1..last);
                if self.kind_at(open) == CallParen {
                    let word = open.checked_sub(1)?;
                    require(FUNCTION_KEYWORDS.contains(&self.text_at(word)))?;
                    (word, parameters.shown().unwrap_or("x"))
                } else if self.after_parameters(parameters).is_none() {
                    (open, parameters.shown()?)
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        self.begins_argument(first).then(|| {
            let body = self.body_from(self.at + 1);
            self.here(foreign::lambda_with_arrow(parameters, body.as_deref()))
        })
    }

    /// Returns `x + 1` for a body `x + 1`, `{ x + 1 }` or `{ return x + 1 }`,
    /// where `first` is the index of its first token.
    pub(super) fn body_from(&self, first: usize) -> Option<String> {
        if self.kind_at(first) != LBrace || self.begins_record(first + 1) {
            return self.whole_expression(first)?.translated();
        }
        let mut inside = self.inside(first)?;
        inside.first += usize::from(self.kind_at(inside.first) == KwReturn);
        inside.value()
    }

    /// Returns the first token after the parameters: the `:` of `x, y: x + y`.
    fn after_parameters(&self, part: Part<'_>) -> Option<usize> {
        (part.first..part.end).find(|&at| !matches!(self.kind_at(at), Ident | Wild | Comma))
    }

    /// Explains `fn(x) { x + 1 }` as an argument, whose `{` is the token.
    pub(super) fn braced_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let open = self.opening_of(last)?;
        let word = open.checked_sub(1)?;
        require(
            self.kind(0) == LBrace && self.kind_at(open) == CallParen && self.begins_function(word),
        )?;
        let body = self.body_from(self.at);
        self.function_keyword(word, self.part(open + 1..last), body.as_deref())
    }

    /// Explains `lambda x, y: x + y` and `fn x -> x + 1`, whose first
    /// parameter is the token.
    pub(super) fn python_lambda(&self) -> Option<SyntaxError> {
        let word = self.at.checked_sub(1)?;
        let end = self.after_parameters(self.row())?;
        require(
            self.begins_function(word) && matches!(self.kind_at(end), Colon | Arrow | FatArrow),
        )?;
        let body = self.body_from(end + 1);
        self.function_keyword(word, self.part(self.at..end), body.as_deref())
    }

    /// Whether the token at `word` is the `fn` of an argument `fn(x) …`.
    fn begins_function(&self, word: usize) -> bool {
        FUNCTION_KEYWORDS.contains(&self.text_at(word)) && self.begins_argument(word)
    }

    fn function_keyword(
        &self,
        word: usize,
        parameters: Part<'_>,
        body: Option<&str>,
    ) -> Option<SyntaxError> {
        let fix = fixes::write_lambda(parameters.shown(), body);
        let message = foreign::unknown_keyword(self.text_at(word), fix);
        Some(SyntaxError::new(self.part(word..word + 1).span()?, message))
    }

    /// Explains a bar where an expression was expected, as in `f(|| 1)` and
    /// `x = |y| y`.
    pub(super) fn misplaced_lambda(&self, likely: Option<SyntaxError>) -> SyntaxError {
        if self.kind(-1) != Bar {
            return self.here(expressions::lambda_outside_call());
        }
        if self.begins_lambda(self.at - 1) {
            return self.error_at(-1, 0, expressions::lambda_needs_parameter());
        }
        self.misplaced_token(likely)
    }

    /// Explains `\x y -> x + y`, whose `\` is the token.
    pub(super) fn backslash(&self) -> Message {
        let first = self.at + 1;
        let end = self
            .after_parameters(self.row_from(first))
            .unwrap_or(first + 1);
        let parameters: Vec<&str> = (first..end)
            .filter(|&at| self.kind_at(at) != Comma)
            .map(|at| self.text_at(at))
            .collect();
        let body = (self.kind_at(end) == Arrow)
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
        let calls_effect = (self.tokens_in(body)).any(|at| self.kind_at(at) == EffectIdent);
        blocks::lambda_with_name(function, &read, calls_effect)
    }

    /// Returns the names that a lambda's `body` reads from the function around
    /// it: `n` for `f = |x| x + n` in `g(n) -> …`.
    fn names_read(&self, parameters: Span, body: Span) -> Vec<&'a str> {
        let first = self.line + 1;
        let head_end = (first..self.at)
            .find(|&at| matches!(self.kind_at(at), Arrow | Eq | KwExpect | KwIf))
            .unwrap_or(self.at);
        // The `f` of `f = |x| …`.
        let bound = (first..self.at)
            .take_while(|&at| self.tokens[at].start < parameters.start)
            .filter(|&at| self.kind_at(at) == Eq)
            .last()
            .map_or(first, |equals| equals - 1);
        let mut read: Vec<&str> = Vec::new();
        for at in self.tokens_in(body).filter(|&at| self.is_variable(at)) {
            let name = self.text_at(at);
            let is_named = |at: usize| self.is_variable(at) && self.text_at(at) == name;
            // A name that is called, as in `h(x)`, is most likely a function
            // of the file, unless it's a parameter.
            let is_called = self.kind_at(at + 1) == CallParen;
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
            .filter(|&at| self.begins_lambda(at))
            .any(|open| {
                (open + 1..self.tokens.len())
                    .take_while(|&at| self.kind_at(at) != Bar)
                    .any(|at| self.text_at(at) == name)
            })
    }

    /// Whether the token at `at` is a name, and not a member, as in `r.x`, or a
    /// field, as in `{x: 1}`.
    fn is_variable(&self, at: usize) -> bool {
        matches!(self.kind_at(at), Ident | EffectIdent)
            && self.kind_at(at - 1) != Dot
            && self.kind_at(at + 1) != Colon
    }

    fn tokens_in(&self, span: Span) -> impl Iterator<Item = usize> + '_ {
        let tokens = self.tokens;
        (self.line..tokens.len())
            .skip_while(move |&at| tokens[at].start < span.start)
            .take_while(move |&at| tokens[at].start < span.end)
    }
}
