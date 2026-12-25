//! Parses everything that starts with a `(`:
//!
//! - `(a, b)` is a tuple
//! - `(A then 1)` and `(A return 1)` are arms. After `is`, arms can also have
//!   guards, as in `(n if n > 3 then 1 else 2)`
//! - `(x = a)` is a block, and so is anything with several lines
//! - `(a)` is an expression in parentheses

use super::{Parsed, Parser, finish, one_tuple};
use crate::ast::{ExprId, ExprKind, Name, Tree};
use crate::block_line::{BlockLine, arrow_parameters};
use crate::code::{Part, is_short};
use crate::discarded::discarded;
use crate::error::{LateCheck, SyntaxError};
use crate::lex::{Kind, Token};
use crate::patterns::{Patterns, Written};
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::conditions::{self, NestedIf};
use faun_diagnostics::syntax::definitions::NamedFunction;
use faun_diagnostics::syntax::expressions;

/// Returns the value of `line`. A binding or an early return is an error,
/// because only a block can contain one.
fn value_of(
    tree: &Tree,
    line: Written,
    rejected: fn(blocks::BlockLine) -> Message,
) -> Parsed<ExprId> {
    let found = match line {
        Written::Value(value) => return Ok(value),
        Written::Binding { .. } => blocks::BlockLine::Binding,
        Written::Else { .. } | Written::If { .. } => blocks::BlockLine::EarlyReturn,
    };
    Err(SyntaxError::late(
        LateCheck::LineAsMember,
        line.span(tree),
        rejected(found),
    ))
}

impl Parser<'_> {
    pub(super) fn parenthesized(&mut self) -> Parsed<ExprId> {
        let is_match = self.at > 0 && self.tokens[self.at - 1].kind == Kind::KwIs;
        let open = self.bump();
        let begins_block = !is_match && self.breaks_line();
        let first = self.statement()?;
        if begins_block {
            self.not_a_definition(open, first)?;
        }
        match self.peek() {
            Kind::Comma => {
                let first = value_of(&self.tree, first, blocks::line_in_tuple)?;
                self.tuple(open, first)
            }
            // `arms` reports the `->` that other languages use here.
            Kind::KwThen | Kind::KwReturn | Kind::Arrow => {
                self.not_a_bare_return()?;
                let first = value_of(&self.tree, first, blocks::line_in_pattern)?;
                self.arms(open, first)
            }
            // Without an `is` before the `(`, an `if` starts the block's next line.
            Kind::KwIf if is_match => {
                let first = value_of(&self.tree, first, blocks::line_in_pattern)?;
                self.arms(open, first)
            }
            _ if self.begins_next_line() => self.lines_from(open, first),
            _ => {
                let Written::Value(first) = first else {
                    return self.lines_from(open, first);
                };
                self.note("`,`");
                self.note("`then`");
                self.note("a new line");
                let close = self.expect(Kind::RParen, "`)`")?;
                Ok(self.add(open.span().through(close.span()), ExprKind::Paren(first)))
            }
        }
    }

    /// Parses a line of a block. `if a return b` is an early return, and any other
    /// `if` is an expression.
    fn statement(&mut self) -> Parsed<Written> {
        self.no_expect_in_a_block()?;
        self.no_module_line_in_a_block()?;
        if self.peek() != Kind::KwIf {
            let value = self.expr()?;
            return self.statement_after(value);
        }
        let keyword = self.bump();
        let condition = self.condition()?;
        if self.peek() != Kind::KwReturn {
            self.note("`return`");
            let ternary = self.if_after(keyword, condition)?;
            self.after_ternary(ternary)?;
            return Ok(Written::Value(ternary));
        }
        let early_return = self.return_expr()?;
        if self.peek() == Kind::KwElse {
            return Err(self.here(conditions::early_return_with_else()));
        }
        Ok(Written::If {
            span: keyword.span().through(self.tree[early_return].span),
            condition,
            early_return,
        })
    }

    fn statement_after(&mut self, value: ExprId) -> Parsed<Written> {
        if self.eat(Kind::Eq).is_some() {
            let name = match self.tree[value].kind {
                ExprKind::Name(name) => Some(name),
                _ => None,
            };
            self.no_lambda_as_value(name)?;
            let bound = self.expr()?;
            self.no_arrow_after(name, bound)?;
            if self.peek() == Kind::KwElse {
                return Err(self.binding_with_else(value, bound));
            }
            return Ok(Written::Binding {
                pattern: value,
                value: bound,
            });
        }
        if self.eat(Kind::KwElse).is_some() {
            if self.peek().begins_expression() {
                let written = match self.peek() {
                    Kind::LParen => Some("return ( … )".to_owned()),
                    _ => (self.code().operand_from(self.at))
                        .and_then(Part::shown)
                        .map(|value| format!("return {value}")),
                };
                return Err(self.here(conditions::else_without_return(written.as_deref())));
            }
            let otherwise = self.return_expr()?;
            return Ok(Written::Else {
                span: self.tree[value].span.through(self.tree[otherwise].span),
                condition: value,
                early_return: otherwise,
            });
        }
        Ok(Written::Value(value))
    }

    pub(super) fn return_expr(&mut self) -> Parsed<ExprId> {
        let keyword = self.expect(Kind::KwReturn, "`return`")?;
        self.not_if(NestedIf::AfterReturn)?;
        let value = self.expr()?;
        let span = keyword.span().through(self.tree[value].span);
        Ok(self.add(span, ExprKind::Return(value)))
    }

    fn lines_from(&mut self, open: Token, first: Written) -> Parsed<ExprId> {
        let mark = self.stacks.statements.len();
        self.stacks.statements.push(first);
        while self.begins_next_line() {
            self.no_name_before_line()?;
            let last = *self.stacks.statements.last().expect("a block has a line");
            self.not_a_definition(open, last)?;
            let start = self.at;
            let statement = self.statement()?;
            if !matches!(statement, Written::Value(_)) {
                self.joints.mark_meant(start);
            }
            self.stacks.statements.push(statement);
        }
        let last = *self.stacks.statements.last().expect("a block has a line");
        self.not_a_definition(open, last)?;
        self.note("a new line");
        let close = self.expect(Kind::RParen, "`)`")?;
        let lines = Patterns {
            tree: &mut self.tree,
            source: self.source,
        }
        .statements(&self.stacks.statements[mark..])?;
        self.stacks.statements.truncate(mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::Block(lines)))
    }

    fn tuple(&mut self, open: Token, first: ExprId) -> Parsed<ExprId> {
        let mark = self.stacks.exprs.len();
        self.stacks.exprs.push(first);
        while self.eat(Kind::Comma).is_some() {
            if !self.peek().begins_expression() {
                self.note("an expression");
                break;
            }
            let member = self.expr()?;
            self.stacks.exprs.push(member);
        }
        self.note("`,`");
        let span = open
            .span()
            .through(self.expect(Kind::RParen, "`)`")?.span());
        let members = finish(&mut self.tree, &mut self.stacks.exprs, mark);
        if members.len() == 1 {
            let member = self.tree[self.tree.get(members, 0)].span;
            return Err(one_tuple(span, self.short(member)));
        }
        Ok(self.add(span, ExprKind::Tuple(members)))
    }

    /// Rejects a line that starts with `return`. An early return needs a
    /// condition, as in `if a return b`.
    fn not_a_bare_return(&self) -> Parsed<()> {
        if self.peek() != Kind::KwReturn || !self.breaks_line() {
            return Ok(());
        }
        Err(SyntaxError::late(
            LateCheck::LineAsMember,
            self.current.span(),
            conditions::return_of_last_value(),
        ))
    }

    /// Rejects a name with another line after it on its row, such as `let` in
    /// `let x = 1`. It's most likely a keyword of another language, so it is
    /// reported here even if the file has other errors.
    fn no_name_before_line(&self) -> Parsed<()> {
        match self.stacks.statements.last() {
            Some(&Written::Value(value))
                if matches!(
                    self.tree[value].kind,
                    ExprKind::Name(_) | ExprKind::Member(..)
                ) && !self.breaks_line() =>
            {
                Err(discarded(&self.tree, value, self.source).error)
            }
            _ => Ok(()),
        }
    }

    /// Rejects `f(x) -> …` in a block, which can't contain definitions.
    fn not_a_definition(&self, open: Token, read: Written) -> Parsed<()> {
        let line = BlockLine {
            tree: &self.tree,
            source: self.source,
            open,
            read,
            rest: &self.tokens[self.at..],
        };
        line.definition().map_or(Ok(()), Err)
    }

    fn no_expect_in_a_block(&self) -> Parsed<()> {
        if self.peek() != Kind::KwExpect {
            return Ok(());
        }
        let condition = self.code().value_after(self.at);
        Err(self.here(blocks::expect_in_block(condition.as_deref())))
    }

    fn no_module_line_in_a_block(&self) -> Parsed<()> {
        if !matches!(self.peek(), Kind::KwImport | Kind::KwExport) {
            return Ok(());
        }
        let keyword = self.current.text(self.source);
        Err(self.here(blocks::module_line_in_block(keyword)))
    }

    /// Rejects `if a then b else c = 1` and a second `else`.
    fn after_ternary(&self, ternary: ExprId) -> Parsed<()> {
        match self.peek() {
            Kind::Eq => Err(SyntaxError::new(
                self.tree[ternary].span,
                conditions::if_as_pattern(),
            )),
            Kind::KwElse => {
                let written = self.short(self.tree[ternary].span);
                Err(self.here(conditions::if_with_second_else(written)))
            }
            _ => Ok(()),
        }
    }

    fn binding_with_else(&self, pattern: ExprId, value: ExprId) -> SyntaxError {
        let [pattern_text, value_text] =
            [pattern, value].map(|part| self.tree[part].span.text(self.source));
        let is_name = matches!(self.tree[pattern].kind, ExprKind::Name(name)
            if !name.is_capitalised(self.source));
        let is_long = pattern_text.contains('\n') || value_text.contains('\n');
        self.here(if is_name || is_long {
            blocks::binding_with_else()
        } else {
            let early_return = self.code().return_after(self.at);
            blocks::pattern_with_else(pattern_text, value_text, early_return)
        })
    }

    /// Rejects `f = |x| x + 1`. A function with a name is written `f(x) -> x + 1`.
    pub(super) fn no_lambda_as_value(&mut self, bound: Option<Name>) -> Parsed<()> {
        let Some(name) = bound.filter(|_| self.peek() == Kind::Bar) else {
            return Ok(());
        };
        let bar = self.current.span();
        let Ok(lambda) = self.lambda() else {
            return Err(SyntaxError::new(bar, expressions::lambda_outside_call()));
        };
        let ExprKind::Lambda(parameters, body) = self.tree[lambda].kind else {
            unreachable!("a lambda is one")
        };
        let [first, last] =
            [0, parameters.len() - 1].map(|at| self.tree[self.tree.get(parameters, at)].span());
        let parameters = first.through(last);
        let body = self.tree[body].span;
        let written = body.text(self.source);
        let function = NamedFunction {
            name: name.text(self.source),
            parameters: parameters.text(self.source),
            body: is_short(written).then_some(written),
        };
        let message = (self.unexpected()).function_as_value(function, parameters, body);
        Err(SyntaxError::new(parameters, message))
    }

    /// Rejects `f = (a, b) -> …`, which is a lambda in other languages.
    pub(super) fn no_arrow_after(&self, bound: Option<Name>, value: ExprId) -> Parsed<()> {
        let Some(name) = bound.filter(|_| self.peek() == Kind::Arrow) else {
            return Ok(());
        };
        let Some(written) = arrow_parameters(&self.tree, value, self.source) else {
            return Ok(());
        };
        let code = self.code();
        let body = code.value_after(self.at);
        let function = NamedFunction {
            name: name.text(self.source),
            parameters: &written,
            body: body.as_deref(),
        };
        let parameters = self.tree[value].span;
        let body = code
            .expression_from(self.at + 1)
            .and_then(Part::span)
            .unwrap_or_default();
        let message = self
            .unexpected()
            .function_as_value(function, parameters, body);
        Err(SyntaxError::new(parameters, message))
    }
}
