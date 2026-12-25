use super::recovery::Enclosing;
use super::types::Signature;
use super::{Parsed, Parser, Spanned, name};
use crate::ast::{ExprId, ExprKind, Results};
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::lines::{Head, Line, MethodBlock, Typed};
use crate::nearby::{is_short, snake_case};
use crate::unexpected::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::conditions::{self, Case};
use faun_diagnostics::syntax::definitions;
use faun_diagnostics::syntax::{blocks, foreign, tokens as token_errors};

fn uncapitalised(name: &str) -> String {
    let mut characters = name.chars();
    characters.next().map_or_else(String::new, |first| {
        format!("{}{}", first.to_ascii_lowercase(), characters.as_str())
    })
}

impl Parser<'_> {
    pub(super) fn line(&mut self) -> Parsed<Line> {
        match self.peek() {
            Kind::KwPackage => self.package().map(Line::Header),
            Kind::KwImport => self.import().map(Line::Import),
            Kind::KwExport => self.exports().map(Line::Exports),
            Kind::KwExpect => {
                let keyword = self.bump();
                let value = self.expr()?;
                self.no_equals_after_expect(value)?;
                Ok(Line::Expect(keyword.span(), value))
            }
            Kind::TypeIdent => self.type_line(),
            Kind::Ident | Kind::EffectIdent => self.definition(),
            _ => Err(self.no_head()),
        }
    }

    fn definition(&mut self) -> Parsed<Line> {
        let head = self.head()?;
        let value_name = head.arguments.is_none().then_some(head.name);
        match self.peek() {
            Kind::Colon => {
                self.no_colon_before_body(head)?;
                self.bump();
                let typed = self.typed()?;
                self.no_value_after(head)?;
                Ok(Line::Signature(head, typed))
            }
            Kind::KwIf | Kind::Arrow => self.clause(head),
            Kind::Eq => {
                self.bump();
                self.no_lambda_as_value(value_name)?;
                let value = self.expr()?;
                self.no_binding_after()?;
                self.no_arrow_after(value_name, value)?;
                Ok(Line::Value { head, value })
            }
            // `a.add : …` on its own line is a constraint after a line that
            // did not end with `&`.
            Kind::Dot
                if head.arguments.is_none()
                    && matches!(self.tokens[self.at + 1..], [_, after, ..] if after.kind == Kind::Colon) =>
            {
                let constraint = head.span.through(self.tokens[self.at + 1].span());
                Err(SyntaxError::new(
                    constraint,
                    definitions::bound_needs_ampersand(),
                ))
            }
            Kind::Eof | Kind::RParen | Kind::Dot => Err(self.defines_nothing(head)),
            _ if self.breaks_line() => Err(self.defines_nothing(head)),
            _ => {
                self.note("`->`");
                self.note("`:`");
                self.note("`=`");
                Err(self.fail())
            }
        }
    }

    fn head(&mut self) -> Parsed<Head> {
        let token = self.bump();
        let name = name(token);
        if self.peek() != Kind::CallParen {
            return Ok(Head {
                name,
                arguments: None,
                span: token.span(),
            });
        }
        let Spanned { value, span: end } = self.arguments()?;
        Ok(Head {
            name,
            arguments: Some(value),
            span: token.span().through(end),
        })
    }

    /// An indented line is taken for one of a body above it, whose
    /// parentheses are missing.
    fn defines_nothing(&self, head: Head) -> SyntaxError {
        let Head {
            name,
            arguments,
            span,
        } = head;
        let start = usize::try_from(span.start).expect("u32 fits usize");
        let is_indented = self.source[..start].ends_with([' ', '\t']);
        let asserted = Unexpected {
            at: self.line,
            ..self.unexpected()
        }
        .asserted();
        // `f(x)) -> …` in a method block, which that bracket ends.
        if self.peek() == Kind::RParen
            && !self.breaks_line()
            && matches!(self.tokens[self.at + 1].kind, Kind::Arrow | Kind::KwIf)
        {
            return self.here(token_errors::unopened(")", "("));
        }
        if let Some(error) = self.unexpected().declaration() {
            return error;
        }
        if let Some(message) = self.unexpected().guard() {
            return self.here(message);
        }
        if let Some(message) = self.body_below(head) {
            return SyntaxError::new(span, message);
        }
        let message = asserted.unwrap_or_else(|| {
            let name = name.text(self.source);
            match (arguments, self.peek()) {
                _ if is_indented => definitions::indented_line_defines_nothing(),
                (Some(_), _) | (None, Kind::Dot) => definitions::call_defines_nothing(),
                (None, Kind::LParen) => definitions::name_above_parenthesis(name),
                (None, _) => definitions::name_defines_nothing(name),
            }
        });
        SyntaxError::new(span, message)
    }

    /// `f(x)` above the lines of its body, with no `->` between them.
    fn body_below(&self, head: Head) -> Option<Message> {
        let parameters = head.arguments?;
        let are_parameters = self.tree[parameters].iter().all(|&parameter| {
            matches!(
                self.tree[parameter].kind,
                ExprKind::Name(_) | ExprKind::Wild
            )
        });
        let is_below = self.peek() != Kind::Eof
            && self.breaks_line()
            && self.unexpected().column(self.at) > self.unexpected().column(self.line);
        (are_parameters && is_below)
            .then(|| foreign::function_without_arrow(head.span.text(self.source)))
    }

    /// Every line begins with a keyword, a type's name, or the name it
    /// defines.
    fn no_head(&self) -> SyntaxError {
        let token = self.current;
        let error = self.unexpected();
        if !token.kind.begins_expression() {
            return error.binding_after_where().unwrap_or_else(|| error.error());
        }
        error
            .known_mistake()
            .unwrap_or_else(|| SyntaxError::new(token.span(), definitions::line_needs_name()))
    }

    fn type_line(&mut self) -> Parsed<Line> {
        let head = self.head()?;
        match self.peek() {
            Kind::Eq => {
                self.bump();
                if self.peek() == Kind::KwWhere {
                    Ok(Line::Constraints(head, self.constraints()?))
                } else if let Some(error) = self.value_as_type(head) {
                    Err(error)
                } else {
                    Ok(Line::Alias(head, self.ty()?))
                }
            }
            Kind::Colon => {
                self.bump();
                Ok(Line::Data(head, self.typed()?))
            }
            Kind::Arrow | Kind::KwIf => Err(self.type_as_function_name()),
            _ => {
                self.note("`=`");
                self.note("`:`");
                Err(self.fail())
            }
        }
    }

    /// `LIMIT = 5`, whose value no type begins with.
    fn value_as_type(&self, head: Head) -> Option<SyntaxError> {
        if head.arguments.is_some() {
            return None;
        }
        let name = head.name;
        let is_value = matches!(
            self.peek(),
            Kind::Number | Kind::Decimal | Kind::Minus | Kind::StrStart | Kind::Char | Kind::KwIf
        );
        let written = name.text(self.source);
        is_value.then(|| {
            SyntaxError::new(
                name.0,
                foreign::capitalized_value(
                    written,
                    &snake_case(written),
                    (self.at.checked_sub(1))
                        .and_then(|equals| self.unexpected().value_after(equals))
                        .as_deref(),
                ),
            )
        })
    }

    fn type_as_function_name(&self) -> SyntaxError {
        // `f : List Nat -> Nat` reads as two lines at `Nat`.
        let above = Unexpected {
            line: self.row_start(self.line),
            at: self.line,
            expected: &["a new line", "`=>`"],
            ..self.unexpected()
        };
        let mistake = (above.line < self.line)
            .then(|| above.likely_mistake())
            .flatten();
        mistake.unwrap_or_else(|| {
            let name = self.tokens[self.line];
            let written = name.text(self.source);
            SyntaxError::new(
                name.span(),
                definitions::type_name_as_function(written, &uncapitalised(written)),
            )
        })
    }

    /// Implements `clause`, which is `-> body` or guards after its head.
    fn clause(&mut self, head: Head) -> Parsed<Line> {
        let results = if self.peek() == Kind::KwIf {
            self.guards(Case::Clause)?
        } else {
            self.expect(Kind::Arrow, "`->`")?;
            let body = self.expr()?;
            if self.peek() == Kind::KwIf {
                return Err(self.unexpected().known_mistake().unwrap_or_else(|| {
                    SyntaxError::new(self.current.span(), conditions::condition_after_result())
                }));
            }
            Results::unguarded(body)
        };
        self.no_binding_after()?;
        let last = self.tree.branches(results).last();
        let last = last.expect("a clause has a result").result;
        Ok(Line::Clause {
            head,
            results,
            end: self.tree[last].span,
        })
    }

    /// A binding cannot follow a clause's or an `expect`'s body, because a
    /// binding after `->` needs a block.
    fn no_binding_after(&self) -> Parsed<()> {
        if self.peek() == Kind::Eq {
            return Err(self
                .unexpected()
                .known_mistake()
                .unwrap_or_else(|| self.here(blocks::binding_outside_block())));
        }
        Ok(())
    }

    fn no_equals_after_expect(&self, condition: ExprId) -> Parsed<()> {
        if self.peek() != Kind::Eq {
            return Ok(());
        }
        // Below its `expect`, a line with `=` is a binding.
        let first = self.tree[condition].span.start;
        let begins_line = self
            .tokens
            .iter()
            .any(|token| token.start == first && token.begins_line(self.source));
        if begins_line {
            return self.no_binding_after();
        }
        let left = self.tree[condition].span.text(self.source);
        let written = self
            .unexpected()
            .value_after(self.at)
            .map(|right| format!("{left} == {right}"))
            .filter(|written| is_short(written));
        Err(self
            .unexpected()
            .known_mistake()
            .unwrap_or_else(|| self.here(blocks::expect_with_equals(written.as_deref()))))
    }

    /// `f(x):` above the lines of its body.
    fn no_colon_before_body(&self, head: Head) -> Parsed<()> {
        let is_function = head.arguments.is_some();
        if !is_function || !self.tokens[self.at + 1].begins_line(self.source) {
            return Ok(());
        }
        let head = head.span.text(self.source);
        Err(self.here(foreign::function_with_mark(":", head, None)))
    }

    fn no_value_after(&self, head: Head) -> Parsed<()> {
        if self.peek() != Kind::Eq || head.arguments.is_some() {
            return Ok(());
        }
        let name = head.span.text(self.source);
        let value = self.unexpected().value_after(self.at);
        Err(self.here(definitions::signature_with_value(name, value.as_deref())))
    }

    fn typed(&mut self) -> Parsed<Typed> {
        let start = self.current.span();
        let Signature {
            parameters,
            arrow,
            result,
        } = self.signature()?;
        let constraints = match self.peek() {
            Kind::KwWhere => Some(self.constraints()?),
            _ => None,
        };
        let methods = match self.peek() {
            Kind::Dot => {
                let dot = self.bump().span();
                let open = dot.through(self.expect(Kind::LParen, "`(`")?.span());
                let mut lines = Vec::new();
                self.lines(Enclosing::MethodBlock, |_, read| lines.push(read));
                let close = self.expect(Kind::RParen, "`)`")?;
                Some(MethodBlock {
                    lines,
                    open,
                    end: close.span(),
                })
            }
            _ => None,
        };
        Ok(Typed {
            start,
            parameters,
            arrow,
            result,
            constraints,
            methods,
        })
    }
}
