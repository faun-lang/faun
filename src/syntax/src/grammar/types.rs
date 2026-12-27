//! Parses types, and the `where` of a signature.

use super::{Empty, Parsed, Parser, name, one_tuple};
use crate::ast::{
    Arrow, Constraint, ConstructorDecl, Pooled, Run, SignatureType, Span, Type, TypeField, TypeId,
    WrittenArrow,
};
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::lines::WhereList;
use faun_diagnostics::syntax::definitions::{self, MisplacedStar, RowKind};
use faun_diagnostics::syntax::foreign;

/// The `*` of a row.
#[derive(Clone, Copy)]
enum Star {
    Absent,
    Last,
    /// `{*, x: A}`, which is an error.
    BeforeMember(Token),
}

/// One side of an arrow. `(A, B)` is two parameters before a `->` and a tuple
/// elsewhere.
#[derive(Clone, Copy)]
enum Operand {
    Listed {
        members: Run<TypeId>,
        span: Span,
        trailing: bool,
    },
    One(TypeId),
}

impl Parser<'_> {
    /// Parses `where a.add : (a, a) -> a & a.zero : a`.
    pub(super) fn constraints(&mut self) -> Parsed<WhereList> {
        self.bump();
        let first = self.constraint()?;
        let mut end = first.span();
        let mut constraints = vec![first];
        while self.eat(Kind::Amp).is_some() {
            let next = self.constraint()?;
            end = next.span();
            constraints.push(next);
        }
        if let Some(comma) = self.eat(Kind::Comma) {
            return Err(SyntaxError::new(
                comma.span(),
                definitions::bounds_with_comma(),
            ));
        }
        self.note("`&`");
        Ok(WhereList {
            constraints: self.tree.run(&constraints),
            end,
        })
    }

    fn constraint(&mut self) -> Parsed<Constraint> {
        if let Some(head) = self.eat(Kind::TypeIdent) {
            self.expect(Kind::CallParen, "`(`")?;
            let arguments = self.listed_types()?.0;
            let close = self.expect(Kind::RParen, "`)`")?;
            return Ok(Constraint::Alias {
                span: head.span().through(close.span()),
                name: name(head),
                arguments,
            });
        }
        let Some(variable) = self.eat(Kind::Ident) else {
            self.note("a bound");
            return Err(self.fail());
        };
        self.expect(Kind::Dot, "`.`")?;
        let member = match self.peek() {
            Kind::Ident | Kind::EffectIdent => self.bump(),
            _ => {
                self.note("a member's name");
                return Err(self.fail());
            }
        };
        self.expect(Kind::Colon, "`:`")?;
        let ty = self.signature()?;
        Ok(Constraint::Member {
            span: variable.span().through(self.tree[ty.result].span()),
            variable: name(variable),
            member: name(member),
            ty,
        })
    }

    pub(super) fn signature(&mut self) -> Parsed<SignatureType> {
        let operand = self.type_operand()?;
        let arrow = match self.peek() {
            Kind::Arrow => Arrow::Pure,
            Kind::FatArrow => Arrow::Effect,
            _ => {
                self.note("`->`");
                self.note("`=>`");
                return Ok(SignatureType {
                    parameters: Run::empty(),
                    arrow: None,
                    result: self.alone(operand)?,
                });
            }
        };
        let arrow = WrittenArrow {
            span: self.bump().span(),
            arrow,
        };
        let parameters = match operand {
            Operand::Listed { members, .. } => members,
            Operand::One(ty) => self.tree.run(&[ty]),
        };
        let result = self.type_operand()?;
        Ok(SignatureType {
            parameters,
            arrow: Some(arrow),
            result: self.alone(result)?,
        })
    }

    pub(super) fn ty(&mut self) -> Parsed<TypeId> {
        let start = self.current.span();
        let SignatureType {
            parameters,
            arrow,
            result,
        } = self.nested(Self::signature)?;
        let Some(WrittenArrow { arrow, .. }) = arrow else {
            return Ok(result);
        };
        Ok(self.tree.add_type(Type::Function {
            span: start.through(self.tree[result].span()),
            parameters,
            arrow,
            result,
        }))
    }

    fn listed_types(&mut self) -> Parsed<(Run<TypeId>, bool)> {
        self.stacked(
            |s| &mut s.types,
            Empty::Rejected,
            begins_type,
            "a type",
            Self::ty,
        )
    }

    fn alone(&mut self, operand: Operand) -> Parsed<TypeId> {
        match operand {
            Operand::One(ty) => Ok(ty),
            Operand::Listed {
                members,
                span,
                trailing,
            } => match members.len() {
                1 if !trailing => Ok(self.tree.get(members, 0)),
                1 => {
                    let member = self.tree[self.tree.get(members, 0)].span();
                    Err(one_tuple(span, self.short(member)))
                }
                _ => Ok(self.tree.add_type(Type::Tuple { span, members })),
            },
        }
    }

    fn type_operand(&mut self) -> Parsed<Operand> {
        let ty = match self.peek() {
            Kind::TypeIdent | Kind::Ident => self.named_type()?,
            Kind::Wild => Type::Hole {
                span: self.bump().span(),
            },
            Kind::LParen => {
                let open = self.bump();
                let (members, trailing) = self.listed_types()?;
                let close = self.expect(Kind::RParen, "`)`")?;
                let span = open.span().through(close.span());
                return Ok(Operand::Listed {
                    members,
                    span,
                    trailing,
                });
            }
            Kind::LBracket => self.row(
                RowKind::Tags,
                Self::constructor,
                |span, constructors, open| Type::Variants {
                    span,
                    constructors,
                    open,
                },
            )?,
            Kind::LBrace => self.row(RowKind::Fields, Self::type_field, |span, fields, open| {
                Type::Record { span, fields, open }
            })?,
            _ => {
                self.note("a type");
                return Err(self.fail());
            }
        };
        Ok(Operand::One(self.tree.add_type(ty)))
    }

    fn named_type(&mut self) -> Parsed<Type> {
        let head = self.bump();
        let arguments = self.type_arguments(head)?;
        Ok(Type::Named {
            name: name(head),
            span: head.span().through(self.last_span()),
            arguments,
        })
    }

    fn constructor(&mut self) -> Parsed<(ConstructorDecl, Span)> {
        let head = self.bump();
        let fields = self.type_arguments(head)?;
        let written = head.span().through(self.last_span());
        let name = name(head);
        Ok((ConstructorDecl { name, fields }, written))
    }

    fn type_field(&mut self) -> Parsed<(TypeField, Span)> {
        let field = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let ty = self.ty()?;
        let written = field.span().through(self.tree[ty].span());
        let name = name(field);
        Ok((TypeField { name, ty }, written))
    }

    fn type_arguments(&mut self, head: Token) -> Parsed<Run<TypeId>> {
        if head.kind != Kind::TypeIdent || self.eat(Kind::CallParen).is_none() {
            return Ok(Run::empty());
        }
        let (arguments, _) = self.listed_types()?;
        self.expect(Kind::RParen, "`)`")?;
        Ok(arguments)
    }

    fn row<T: Pooled>(
        &mut self,
        row: RowKind,
        member: fn(&mut Self) -> Parsed<(T, Span)>,
        build: fn(Span, Run<T>, bool) -> Type,
    ) -> Parsed<Type> {
        let (first, what, close, closing) = match row {
            RowKind::Tags => (Kind::TypeIdent, "a type name", Kind::RBracket, "`]`"),
            RowKind::Fields => (Kind::Ident, "a name", Kind::RBrace, "`}`"),
        };
        let open = self.bump();
        let mut members = Vec::new();
        let mut written = Vec::new();
        let mut read = |parser: &mut Self| {
            let (item, span) = member(parser)?;
            members.push(item);
            written.push(span);
            Ok(())
        };
        let mut star = Star::Absent;
        let begins = |kind| kind == first;
        let empty = !begins(self.peek());
        if self.listed(Empty::Allowed, begins, what, &mut read)? || empty {
            self.note("`*`");
            if let Some(token) = self.eat(Kind::Star) {
                star = Star::Last;
                // In `{*, x}`, x lacks a colon and cannot start a field.
                if self.eat(Kind::Comma).is_some()
                    && begins(self.peek())
                    && (row == RowKind::Tags || self.tokens[self.at + 1].kind == Kind::Colon)
                {
                    self.listed(Empty::Allowed, begins, what, read)?;
                    star = Star::BeforeMember(token);
                }
            }
        }
        if let Some(error) = self.misplaced_star(row, star, &written) {
            return Err(error);
        }
        let span = open.span().through(self.expect(close, closing)?.span());
        Ok(build(
            span,
            self.tree.run(&members),
            matches!(star, Star::Last),
        ))
    }

    fn misplaced_star(&self, row: RowKind, star: Star, written: &[Span]) -> Option<SyntaxError> {
        let here = self.current;
        if matches!(star, Star::Last)
            && self.tokens[self.at - 1].kind == Kind::Star
            && here.kind.is_name()
        {
            return Some(self.here(foreign::row_with_named_rest(row, here.text(self.source))));
        }
        let at_star = here.kind == Kind::Star;
        let (place, misplaced) = match star {
            Star::BeforeMember(star) => (star, MisplacedStar::BeforeMember),
            Star::Last if at_star => (here, MisplacedStar::Second),
            Star::Absent if at_star => (here, MisplacedStar::WithoutComma),
            _ => return None,
        };
        let members: Vec<&str> = written.iter().map(|span| span.text(self.source)).collect();
        Some(SyntaxError::new(
            place.span(),
            definitions::misplaced_star(row, misplaced, &members),
        ))
    }
}

const fn begins_type(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::TypeIdent | Kind::Ident | Kind::Wild | Kind::LParen | Kind::LBracket | Kind::LBrace
    )
}
