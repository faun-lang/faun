use crate::ast::Span;
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::definitions::{self, NamedFunction};
use faun_diagnostics::syntax::expressions;
use faun_diagnostics::syntax::fixes;
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::syntax::tokens;

const FUNCTION_KEYWORDS: [&str; 5] = ["fn", "fun", "func", "function", "lambda"];

impl<'a> Unexpected<'a> {
    pub(super) fn fat_arrow(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::FatArrow) {
            return None;
        }
        let Some(open) = self.opener() else {
            if let Some(defined) = self.arrow_definition(self.code.line) {
                return Some(SyntaxError::new(self.span(0, 0), defined));
            }
            let head = self
                .at
                .checked_sub(1)
                .and_then(|last| self.code.shown(self.code.line, last))
                .unwrap_or("f(x)");
            let body = self.code.value_after(self.at);
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::function_with_mark("=>", head, body.as_deref()),
            ));
        };
        let is_arm = self.code.kind_at(open) == Kind::LParen
            && open > 0
            && self.code.kind_at(open - 1) == Kind::KwIs;
        if is_arm {
            return Some(self.arm_without_then());
        }
        Some(
            self.arrow_lambda().unwrap_or_else(|| {
                SyntaxError::new(self.span(0, 0), foreign::misplaced_fat_arrow())
            }),
        )
    }

    /// `f(x) -> x + 1` for `f = (x) => x + 1`, whose name is at `name`.
    fn arrow_definition(&self, name: usize) -> Option<Message> {
        if !matches!(self.code.kind_at(name), Kind::Ident | Kind::EffectIdent)
            || self.code.kind_at(name + 1) != Kind::Eq
        {
            return None;
        }
        let first = name + 2;
        let last = self.at.checked_sub(1)?;
        let parameters = match self.code.kind_at(first) {
            Kind::Ident | Kind::Wild if first == last => self.code.text_at(first),
            Kind::LParen if self.code.closing_of(first) == Some(last) && first + 1 < last => {
                self.code.shown(first + 1, last - 1)?
            }
            _ => return None,
        };
        Some(definitions::parameters_after_name(NamedFunction {
            name: self.code.text_at(name),
            parameters,
            body: self.code.value_after(self.at).as_deref(),
        }))
    }

    /// A lambda written `x -> …` or `(x, y) -> …` as an argument, whose arrow
    /// is the token.
    pub(super) fn arrow_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let (first, parameters) = match self.code.kind_at(last) {
            Kind::Ident | Kind::Wild => (last, self.code.text_at(last)),
            Kind::RParen => {
                let open = self.code.opening_of(last)?;
                if self.code.kind_at(open) == Kind::CallParen
                    && FUNCTION_KEYWORDS.contains(&self.code.text_at(open.checked_sub(1)?))
                {
                    return self
                        .code
                        .begins_argument(open - 1)
                        .then(|| self.lambda_with_arrow(self.code.shown(open + 1, last - 1)));
                }
                let are_names = (open + 1..last).all(|at| {
                    matches!(
                        self.code.kind_at(at),
                        Kind::Ident | Kind::Wild | Kind::Comma
                    )
                });
                if self.code.kind_at(open) != Kind::LParen || open + 1 == last || !are_names {
                    return None;
                }
                (open, self.code.shown(open + 1, last - 1)?)
            }
            _ => return None,
        };
        self.code
            .begins_argument(first)
            .then(|| self.lambda_with_arrow(Some(parameters)))
    }

    /// Another language's lambda, whose body is after the token.
    fn lambda_with_arrow(&self, parameters: Option<&str>) -> SyntaxError {
        let body = self
            .code
            .expression_end(self.at + 1)
            .and_then(|end| self.code.translated(self.at + 1, end));
        SyntaxError::new(
            self.span(0, 0),
            foreign::lambda_with_arrow(parameters.unwrap_or("x"), body.as_deref()),
        )
    }

    /// `fn(x) { x + 1 }`, whose brace is the token.
    pub(super) fn braced_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let open = self.code.opening_of(last)?;
        let word = open.checked_sub(1)?;
        let is_lambda = self.kind(0) == Some(Kind::LBrace)
            && self.code.kind_at(open) == Kind::CallParen
            && FUNCTION_KEYWORDS.contains(&self.code.text_at(word))
            && self.code.begins_argument(word);
        if !is_lambda {
            return None;
        }
        let body = (self.code.closing_of(self.at)).and_then(|close| {
            let returns = usize::from(self.kind(1) == Some(Kind::KwReturn));
            self.code.value_between(self.at + returns, close)
        });
        Some(SyntaxError::new(
            self.code.span_of(word, word)?,
            foreign::unknown_keyword(
                self.code.text_at(word),
                fixes::write_lambda(self.code.shown(open + 1, last - 1), body.as_deref()),
            ),
        ))
    }

    /// `lambda x, y: x + y` or `fn x -> x + 1`, whose first parameter is the
    /// token.
    pub(super) fn python_lambda(&self) -> Option<SyntaxError> {
        let word = self.at.checked_sub(1)?;
        let end = (self.at..self.code.row_end(self.at)).find(|&at| {
            !matches!(
                self.code.kind_at(at),
                Kind::Ident | Kind::Wild | Kind::Comma
            )
        })?;
        let is_lambda = FUNCTION_KEYWORDS.contains(&self.code.text_at(word))
            && matches!(
                self.code.kind_at(end),
                Kind::Colon | Kind::Arrow | Kind::FatArrow
            )
            && self.code.begins_argument(word);
        if !is_lambda {
            return None;
        }
        let body = self
            .code
            .expression_end(end + 1)
            .and_then(|last| self.code.translated(end + 1, last));
        Some(SyntaxError::new(
            self.span(-1, -1),
            foreign::unknown_keyword(
                self.code.text_at(word),
                fixes::write_lambda(self.code.shown(self.at, end - 1), body.as_deref()),
            ),
        ))
    }

    pub(super) fn misplaced_lambda(&self, token: Token) -> SyntaxError {
        match (self.kind(-2), self.kind(-1)) {
            (Some(Kind::CallParen | Kind::Comma), Some(Kind::Bar)) => {
                SyntaxError::new(self.span(-1, 0), expressions::lambda_needs_parameter())
            }
            (_, Some(Kind::Bar)) => self.other(token),
            _ => SyntaxError::new(token.span(), expressions::lambda_outside_call()),
        }
    }

    /// `\x y -> body`.
    pub(super) fn backslash(&self) -> Message {
        let first = self.at + 1;
        let end = (first..self.code.row_end(first))
            .find(|&at| {
                !matches!(
                    self.code.kind_at(at),
                    Kind::Ident | Kind::Wild | Kind::Comma
                )
            })
            .unwrap_or(first + 1);
        let parameters: Vec<&str> = (first..end)
            .filter(|&at| self.code.kind_at(at) != Kind::Comma)
            .map(|at| self.code.text_at(at))
            .collect();
        let body = (self.code.kind_at(end) == Kind::Arrow)
            .then(|| self.code.expression_end(end + 1))
            .flatten()
            .and_then(|last| self.code.translated(end + 1, last));
        tokens::backslash_before_name(&parameters.join(", "), body.as_deref())
    }

    /// What `f = |x| …` needs in place of its lambda: outside a block a
    /// function, and in one a function that is passed what the lambda reads.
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
        let calls_effect = self
            .code
            .tokens_in(body)
            .any(|at| self.code.kind_at(at) == Kind::EffectIdent);
        blocks::lambda_with_name(function, &read, calls_effect)
    }

    /// The names from this definition that the body of a lambda reads. A
    /// called one is a function, and is from here only as a parameter.
    fn names_read(&self, parameters: Span, body: Span) -> Vec<&'a str> {
        let is_head = |at: &usize| {
            use Kind::{Arrow, Eq, KwExpect, KwIf};
            !matches!(self.code.kind_at(*at), Arrow | Eq | KwExpect | KwIf)
        };
        let head = (self.code.line + 1..self.at).take_while(is_head).count();
        // The name the lambda is given is the one before its `=`.
        let given = (self.code.line + 1..self.at)
            .take_while(|&at| self.code.tokens[at].start < parameters.start)
            .filter(|&at| self.code.kind_at(at) == Kind::Eq)
            .last()
            .map_or(self.code.line + 1, |equals| equals - 1);
        let mut read: Vec<&str> = Vec::new();
        for at in self
            .code
            .tokens_in(body)
            .filter(|&at| self.code.is_value_name(at))
        {
            let name = self.code.text_at(at);
            let is_named = |at: usize| self.code.is_value_name(at) && self.code.text_at(at) == name;
            let end = if self.code.kind_at(at + 1) == Kind::CallParen {
                self.code.line + 1 + head
            } else {
                given
            };
            let is_from_here = (self.code.line + 1..end).any(is_named);
            let is_own = self.code.tokens_in(parameters).any(is_named)
                || self.code.is_parameter_within(name, body);
            if is_from_here && !is_own && !read.contains(&name) {
                read.push(name);
            }
        }
        read
    }
}
