//! Parses lists and records.

use super::{Empty, Listed, Parsed, Parser, finish, name};
use crate::ast::{ExprId, ExprKind, Field};
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::token::Token;
use faun_diagnostics::syntax::expressions;

impl Parser<'_> {
    pub(super) fn list(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let Listed {
            items: elements,
            trailing,
        } = self.exprs(
            Empty::Allowed,
            Kind::begins_expression,
            "an expression",
            Self::expr,
        )?;
        let rest = if elements.is_empty() || trailing {
            self.rest()?
        } else {
            None
        };
        let rest = match rest {
            Some(rest) if self.eat(Kind::Comma).is_some() => Some(self.ending(rest)?),
            rest => rest,
        };
        let close = self.expect(Kind::RBracket, "`]`")?;
        Ok(self.add(
            open.span().through(close.span()),
            ExprKind::List(elements, rest),
        ))
    }

    pub(super) fn record(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let mark = self.stacks.fields.len();
        let Listed { trailing, .. } = self.listed(
            Empty::Allowed,
            |kind| matches!(kind, Kind::Ident | Kind::Wild),
            "a name",
            Self::field,
        )?;
        let fields = finish(&mut self.tree, &mut self.stacks.fields, mark);
        let base = if fields.is_empty() || trailing {
            self.rest()?
        } else {
            None
        };
        if base.is_some() {
            self.eat(Kind::Comma);
        }
        let span = open
            .span()
            .through(self.expect(Kind::RBrace, "`}`")?.span());
        let kind = base.map_or(ExprKind::Record(fields), |base| {
            ExprKind::Update(fields, base)
        });
        Ok(self.add(span, kind))
    }

    /// Parses `a: 1` or `a`, which is short for `a: a`. Also accepts `a.b: 1`,
    /// which updates a field of a field, `a: .add(1)`, which computes a field from
    /// its old value, and `_: 1`, which passes a value without a name in a call
    /// `f.{_: 1}`. Later checks reject them in other records.
    fn field(&mut self) -> Parsed<()> {
        let field = self.bump();
        if field.kind == Kind::Wild {
            return self.wild_field(field);
        }
        let names = self.stacks.names.len();
        self.stacks.names.push(name(field));
        while self.eat(Kind::Dot).is_some() {
            let next = name(self.expect(Kind::Ident, "a field's name")?);
            self.stacks.names.push(next);
        }
        let path = finish(&mut self.tree, &mut self.stacks.names, names);
        let mut reads_old = false;
        let value = match self.eat(Kind::Colon) {
            Some(_) if self.begins_section() => {
                reads_old = true;
                self.nested(Self::section_of_field)?
            }
            Some(_) => self.expr()?,
            None if path.len() == 1 => self.atom(field, ExprKind::Name(name(field))),
            None => {
                let last = self.tree.get(path, path.len() - 1).0;
                let path = field.span().through(last);
                return Err(SyntaxError::new(
                    path,
                    expressions::field_needs_value(path.text(self.source)),
                ));
            }
        };
        self.stacks.fields.push(Field {
            path,
            value,
            reads_old,
        });
        Ok(())
    }

    /// Parses the `: 1` of `_: 1`.
    fn wild_field(&mut self, wild: Token) -> Parsed<()> {
        let names = self.stacks.names.len();
        self.stacks.names.push(name(wild));
        let path = finish(&mut self.tree, &mut self.stacks.names, names);
        if self.eat(Kind::Colon).is_none() {
            self.note("`:`");
            let mut error = self.fail();
            expressions::help_with_wild_field(&mut error.message);
            return Err(error);
        }
        let value = self.expr()?;
        self.stacks.fields.push(Field {
            path,
            value,
            reads_old: false,
        });
        Ok(())
    }

    /// Parses the `*xs` of `[a, *xs]`. A `*` alone is for patterns, and is stored
    /// as a `_`.
    fn rest(&mut self) -> Parsed<Option<ExprId>> {
        self.note("`*`");
        let Some(star) = self.eat(Kind::Star) else {
            return Ok(None);
        };
        let rest = if self.peek().begins_expression() {
            self.expr()?
        } else {
            self.atom(star, ExprKind::Wild)
        };
        Ok(Some(rest))
    }

    /// Parses what follows `*front,` in `[*front, a, *back]`.
    fn ending(&mut self, front: ExprId) -> Parsed<ExprId> {
        let last = self
            .exprs(
                Empty::Allowed,
                |kind| kind == Kind::Star || kind.begins_expression(),
                "an expression",
                Self::ending_element,
            )?
            .items;
        if last.is_empty() {
            return Ok(front);
        }
        let end = self.tree.get(last, last.len() - 1);
        let span = self.tree[front].span.through(self.tree[end].span);
        Ok(self.add(span, ExprKind::Ending(front, last)))
    }

    fn ending_element(&mut self) -> Parsed<ExprId> {
        let start = self.current.span();
        match self.rest()? {
            Some(copied) => {
                let span = start.through(self.tree[copied].span);
                Ok(self.add(span, ExprKind::Spread(copied)))
            }
            None => self.expr(),
        }
    }
}
