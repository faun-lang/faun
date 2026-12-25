//! Parses types, and the `where` of a signature.

use super::{Empty, Listed, Parsed, Parser, Spanned, finish, name, one_tuple};
use crate::ast::{
    Arrow, Constraint, ConstructorDecl, Run, Span, Type, TypeField, TypeId, WrittenArrow,
};
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::lines::WhereList;
use faun_diagnostics::syntax::definitions::{self, MisplacedStar, RowKind};
use faun_diagnostics::syntax::foreign;

/// The brackets and members of `[A, B, *]` or `{x: A, y: B, *}`. Types like these
/// are called rows, and the `*` allows more members.
struct Row {
    kind: RowKind,
    begins: fn(Kind) -> bool,
    member: &'static str,
    member_start: MemberStart,
    close: Kind,
    closing: &'static str,
}

/// The `*` of a [`Row`].
#[derive(Clone, Copy)]
enum Star {
    Absent,
    Last,
    /// `{*, x: A}`, which is an error.
    BeforeMember(Token),
}

enum MemberStart {
    Name,
    NameColon,
}

const TAGS: Row = Row {
    kind: RowKind::Tags,
    begins: |kind| kind == Kind::TypeIdent,
    member: "a type name",
    member_start: MemberStart::Name,
    close: Kind::RBracket,
    closing: "`]`",
};

const FIELDS: Row = Row {
    kind: RowKind::Fields,
    begins: |kind| kind == Kind::Ident,
    member: "a name",
    member_start: MemberStart::NameColon,
    close: Kind::RBrace,
    closing: "`}`",
};

#[derive(Debug)]
struct ReadRow<T> {
    members: Vec<T>,
    open: bool,
    span: Span,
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

/// `(Nat, Nat) -> Nat`, or only `Nat`, which has no parameters or arrow.
pub(super) struct Signature {
    pub(super) parameters: Run<TypeId>,
    pub(super) arrow: Option<WrittenArrow>,
    pub(super) result: TypeId,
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
            let arguments = self.types()?;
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
        let Signature {
            parameters,
            arrow,
            result,
        } = self.signature()?;
        Ok(Constraint::Member {
            span: variable.span().through(self.tree[result].span()),
            variable: name(variable),
            member: name(member),
            parameters,
            arrow,
            result,
        })
    }

    pub(super) fn signature(&mut self) -> Parsed<Signature> {
        let operand = self.type_operand()?;
        let arrow = match self.peek() {
            Kind::Arrow => Arrow::Pure,
            Kind::FatArrow => Arrow::Effect,
            _ => {
                self.note("`->`");
                self.note("`=>`");
                return Ok(Signature {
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
        Ok(Signature {
            parameters,
            arrow: Some(arrow),
            result: self.alone(result)?,
        })
    }

    pub(super) fn ty(&mut self) -> Parsed<TypeId> {
        let start = self.current.span();
        let Signature {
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

    fn types(&mut self) -> Parsed<Run<TypeId>> {
        Ok(self.listed_types()?.items)
    }

    fn listed_types(&mut self) -> Parsed<Listed<Run<TypeId>>> {
        let mark = self.stacks.types.len();
        let Listed { trailing, .. } =
            self.listed(Empty::Rejected, begins_type, "a type", |parser| {
                let ty = parser.ty()?;
                parser.stacks.types.push(ty);
                Ok(())
            })?;
        Ok(Listed {
            items: finish(&mut self.tree, &mut self.stacks.types, mark),
            trailing,
        })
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
        Ok(Operand::One(match self.peek() {
            Kind::TypeIdent => {
                let head = self.bump();
                let Spanned {
                    value: arguments,
                    span: end,
                } = self.type_arguments(head.span())?;
                self.named_type(head, arguments, end)
            }
            Kind::Ident => {
                let variable = self.bump();
                self.named_type(variable, Run::empty(), variable.span())
            }
            Kind::Wild => {
                let span = self.bump().span();
                self.tree.add_type(Type::Hole { span })
            }
            Kind::LParen => {
                let open = self.bump();
                let Listed {
                    items: members,
                    trailing,
                } = self.listed_types()?;
                let close = self.expect(Kind::RParen, "`)`")?;
                return Ok(Operand::Listed {
                    members,
                    span: open.span().through(close.span()),
                    trailing,
                });
            }
            Kind::LBracket => self.variants()?,
            Kind::LBrace => self.record_type()?,
            _ => {
                self.note("a type");
                return Err(self.fail());
            }
        }))
    }

    fn named_type(&mut self, token: Token, arguments: Run<TypeId>, end: Span) -> TypeId {
        self.tree.add_type(Type::Named {
            span: token.span().through(end),
            name: name(token),
            arguments,
        })
    }

    fn variants(&mut self) -> Parsed<TypeId> {
        let ReadRow {
            members: constructors,
            open,
            span,
        } = self.row(&TAGS, |parser| {
            let head = parser.bump();
            let Spanned {
                value: fields,
                span: end,
            } = parser.type_arguments(head.span())?;
            let constructor = ConstructorDecl {
                name: name(head),
                fields,
            };
            Ok(Spanned::new(constructor, head.span().through(end)))
        })?;
        let constructors = self.tree.run(&constructors);
        Ok(self.tree.add_type(Type::Variants {
            span,
            constructors,
            open,
        }))
    }

    fn record_type(&mut self) -> Parsed<TypeId> {
        let ReadRow {
            members: fields,
            open,
            span,
        } = self.row(&FIELDS, |parser| {
            let field = parser.bump();
            parser.expect(Kind::Colon, "`:`")?;
            let ty = parser.ty()?;
            let written = field.span().through(parser.tree[ty].span());
            let field = TypeField {
                name: name(field),
                ty,
            };
            Ok(Spanned::new(field, written))
        })?;
        let fields = self.tree.run(&fields);
        Ok(self.tree.add_type(Type::Record { span, fields, open }))
    }

    fn type_arguments(&mut self, end: Span) -> Parsed<Spanned<Run<TypeId>>> {
        if self.eat(Kind::CallParen).is_none() {
            return Ok(Spanned::new(Run::empty(), end));
        }
        let arguments = self.types()?;
        let close = self.expect(Kind::RParen, "`)`")?;
        Ok(Spanned::new(arguments, close.span()))
    }

    fn row<T>(
        &mut self,
        row: &Row,
        mut member: impl FnMut(&mut Self) -> Parsed<Spanned<T>>,
    ) -> Parsed<ReadRow<T>> {
        let open = self.bump();
        let mut written = Vec::new();
        let mut each = |parser: &mut Self| {
            let Spanned { value: one, span } = member(parser)?;
            written.push(span);
            Ok(one)
        };
        let Listed {
            items: members,
            trailing,
        } = self.separated(Empty::Allowed, row.begins, row.member, &mut each)?;
        let mut star = Star::Absent;
        if members.is_empty() || trailing {
            self.note("`*`");
            if let Some(token) = self.eat(Kind::Star) {
                star = Star::Last;
                if self.eat(Kind::Comma).is_some() && self.is_member_start(row) {
                    self.separated(Empty::Allowed, row.begins, row.member, &mut each)?;
                    star = Star::BeforeMember(token);
                }
            }
        }
        if let Some(error) = self.misplaced_star(row, star, &written) {
            return Err(error);
        }
        let close = self.expect(row.close, row.closing)?;
        Ok(ReadRow {
            members,
            open: matches!(star, Star::Last),
            span: open.span().through(close.span()),
        })
    }

    /// Whether a member follows the `*,` in `{*, x: A}`. A name without a `:`, as
    /// in `{*, x}`, isn't one.
    fn is_member_start(&self, row: &Row) -> bool {
        (row.begins)(self.peek())
            && (matches!(row.member_start, MemberStart::Name)
                || self.tokens[self.at + 1].kind == Kind::Colon)
    }

    fn misplaced_star(&self, row: &Row, star: Star, written: &[Span]) -> Option<SyntaxError> {
        let here = self.current;
        if matches!(star, Star::Last)
            && self.tokens[self.at - 1].kind == Kind::Star
            && here.kind.is_name()
        {
            return Some(self.here(foreign::row_with_named_rest(
                row.kind,
                here.text(self.source),
            )));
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
            definitions::misplaced_star(row.kind, misplaced, &members),
        ))
    }
}

const fn begins_type(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::TypeIdent | Kind::Ident | Kind::Wild | Kind::LParen | Kind::LBracket | Kind::LBrace
    )
}
