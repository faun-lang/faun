//! A recursive-descent parser for the grammar in `grammar.ebnf`.
//!
//! Each grammar rule is a method here, and the `ebnf` tests check that the
//! next token is always enough to choose between rules.
//!
//! Each line of a file is one item, such as `f(x) -> x + 1`. A body with
//! several lines is in parentheses, which makes it a single expression. This
//! module reads a line's parts, [`lines`](super::lines) converts it to an item
//! and [`patterns`](super::patterns) converts expressions to patterns.
//!
//! After an error, parsing continues at the next line, so one run can report
//! several.

mod blocks;
mod collections;
mod conditions;
mod definitions;
mod directives;
mod expressions;
pub(super) mod operators;
mod recovery;
mod types;

use super::ast::Module;
use super::ast::{
    Arm, Expr, ExprId, ExprKind, Field, Guarded, Name, Numeral, NumeralKind, Pooled, Run, Span,
    StringPart, Tree, TypeId,
};
use super::error::{LateCheck, SyntaxError};
use super::joints::Joints;
use super::lex::{Kind, Token};
use super::lines::ItemBuilder;
use super::nearby::short;
use super::patterns::{Patterns, Written};
use super::unexpected::Unexpected;
use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::tokens as token_errors;
use recovery::Enclosing;

type Parsed<T> = Result<T, SyntaxError>;

/// The deepest that an expression, a pattern or a type may nest.
///
/// Every pass recurses over the tree, so what one of them can read is limited here. Real
/// code stays below 20, and a compiler thread has stack for far more.
pub const DEEPEST: u32 = 1000;

pub(crate) fn parse(tokens: &[Token], source: &str) -> File {
    let mut parser = Parser {
        tokens,
        source,
        at: 0,
        line: 0,
        current: tokens[0],
        expected: Vec::new(),
        errors: Vec::new(),
        tree: Tree::default(),
        stacks: Stacks::default(),
        joints: Joints::default(),
        depth: Depth::default(),
    };
    let mut items = Vec::new();
    let mut builder = ItemBuilder::new(source);
    parser.lines(Enclosing::File, |parser, read| {
        items.push(builder.item(&mut parser.tree, read));
    });
    if parser.errors.len() >= ERRORS_SHOWN {
        parser.errors.truncate(ERRORS_SHOWN);
        token_errors::note_reading_stopped(&mut parser.errors[0].message);
    }
    File {
        module: Module {
            items,
            tree: parser.tree,
        },
        first_item_error: builder.into_first_error(),
        errors: parser.errors,
        joints: parser.joints,
    }
}

pub(crate) struct File {
    pub(crate) module: Module,
    /// Lines that could not be parsed.
    pub(crate) errors: Vec<SyntaxError>,
    /// The first line that was parsed but isn't a valid item, such as
    /// `f() -> 1`. It is reported only if `errors` is empty.
    pub(crate) first_item_error: Option<SyntaxError>,
    pub(crate) joints: Joints,
}

struct Parser<'a> {
    tokens: &'a [Token],
    source: &'a str,
    at: usize,
    /// The index of the first token of the innermost line of items.
    line: usize,
    /// A copy of the token at `at`, so that peeking is one load.
    current: Token,
    expected: Vec<&'static str>,
    errors: Vec<SyntaxError>,
    tree: Tree,
    stacks: Stacks,
    joints: Joints,
    depth: Depth,
}

/// How deep the parser is in a line's tree. An operator, a call or a member
/// is above the operand before it, which is read first, so the depth reached
/// inside that operand is kept for them to add to.
#[derive(Clone, Copy, Debug, Default)]
struct Depth {
    here: u32,
    reached: u32,
}

struct Spanned<T> {
    value: T,
    span: Span,
}

impl<T> Spanned<T> {
    const fn new(value: T, span: Span) -> Self {
        Self { value, span }
    }
}

impl Parser<'_> {
    const fn peek(&self) -> Kind {
        self.current.kind
    }

    const fn seek(&mut self, at: usize) {
        self.at = at;
        self.current = self.tokens[at];
    }

    /// Whether a line break stands before the next token. It words errors and
    /// recovers from them, and decides nothing about a valid program.
    fn breaks_line(&self) -> bool {
        self.current.begins_line(self.source)
    }

    /// Whether another line of a block or of arms follows.
    fn next_line(&mut self) -> bool {
        if self.breaks_line() {
            return !matches!(self.peek(), Kind::RParen | Kind::Eof);
        }
        let follows = self.peek().begins_expression();
        if follows {
            self.join_lines();
        }
        follows
    }

    fn join_lines(&mut self) {
        self.joints.join(self.at, self.line);
    }

    fn bump(&mut self) -> Token {
        let token = self.current;
        if token.kind != Kind::Eof {
            self.seek(self.at + 1);
        }
        self.expected.clear();
        token
    }

    fn eat(&mut self, kind: Kind) -> Option<Token> {
        (self.peek() == kind).then(|| self.bump())
    }

    fn expect(&mut self, kind: Kind, what: &'static str) -> Parsed<Token> {
        self.eat(kind).ok_or_else(|| {
            self.note(what);
            self.fail()
        })
    }

    fn note(&mut self, what: &'static str) {
        if !self.expected.contains(&what) {
            self.expected.push(what);
        }
    }

    /// Implements `xs = x [ "," [ xs ] ]`, which may be absent where `empty`
    /// allows it.
    fn listed(
        &mut self,
        empty: Empty,
        begins: fn(Kind) -> bool,
        what: &'static str,
        mut item: impl FnMut(&mut Self) -> Parsed<()>,
    ) -> Parsed<Listed<usize>> {
        let mut count = 0;
        while empty == Empty::Refused && count == 0 || begins(self.peek()) {
            item(self)?;
            count += 1;
            if self.eat(Kind::Comma).is_none() {
                self.note("`,`");
                return Ok(Listed {
                    items: count,
                    trailing: false,
                });
            }
        }
        self.note(what);
        Ok(Listed {
            items: count,
            trailing: count > 0,
        })
    }

    fn separated<T>(
        &mut self,
        empty: Empty,
        begins: fn(Kind) -> bool,
        what: &'static str,
        mut item: impl FnMut(&mut Self) -> Parsed<T>,
    ) -> Parsed<Listed<Vec<T>>> {
        let mut items = Vec::new();
        let Listed { trailing, .. } = self.listed(empty, begins, what, |parser| {
            items.push(item(parser)?);
            Ok(())
        })?;
        Ok(Listed { items, trailing })
    }

    fn exprs(
        &mut self,
        empty: Empty,
        begins: fn(Kind) -> bool,
        what: &'static str,
        item: fn(&mut Self) -> Parsed<ExprId>,
    ) -> Parsed<Listed<Run<ExprId>>> {
        let mark = self.stacks.exprs.len();
        let Listed { trailing, .. } = self.listed(empty, begins, what, |parser| {
            let expr = item(parser)?;
            parser.stacks.exprs.push(expr);
            Ok(())
        })?;
        Ok(Listed {
            items: finish(&mut self.tree, &mut self.stacks.exprs, mark),
            trailing,
        })
    }

    /// Reads a part of the tree one level below what contains it.
    fn nested<T>(&mut self, read: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        let outer = self.depth;
        let here = outer.here + 1;
        self.depth = Depth {
            here,
            reached: here,
        };
        let part = self.within_depth().and_then(|()| read(self));
        self.depth = Depth {
            here: outer.here,
            reached: outer.reached.max(self.depth.reached),
        };
        part
    }

    /// Puts the operand read so far one level below what follows it.
    fn wrap(&mut self) -> Parsed<()> {
        self.depth.reached += 1;
        self.within_depth()
    }

    fn within_depth(&self) -> Parsed<()> {
        if self.depth.reached > DEEPEST {
            return Err(SyntaxError::late(
                LateCheck::Depth,
                self.current.span(),
                token_errors::nested_too_deeply(DEEPEST),
            ));
        }
        Ok(())
    }

    /// The error of a mistake at the next token.
    fn here(&self, message: Message) -> SyntaxError {
        SyntaxError::new(self.current.span(), message)
    }

    fn fail(&self) -> SyntaxError {
        self.unexpected().error()
    }

    fn unexpected(&self) -> Unexpected<'_> {
        Unexpected {
            tokens: self.tokens,
            line: self.line,
            at: self.at,
            source: self.source,
            expected: &self.expected,
        }
    }

    fn any_name(&mut self) -> Parsed<Token> {
        if self.peek().is_name() {
            Ok(self.bump())
        } else {
            self.note("a name");
            Err(self.fail())
        }
    }

    fn short(&self, span: Span) -> Option<&str> {
        short(span, self.source)
    }

    const fn patterns(&mut self) -> Patterns<'_> {
        Patterns {
            tree: &mut self.tree,
            source: self.source,
        }
    }

    fn token_after(&self, offset: u32) -> Token {
        let at = self.tokens.partition_point(|token| token.end <= offset);
        self.tokens[at.min(self.tokens.len() - 1)]
    }

    fn add(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.tree.add(Expr { span, kind })
    }

    fn atom(&mut self, token: Token, kind: ExprKind) -> ExprId {
        self.add(token.span(), kind)
    }
}

/// A list's members are pushed above those of any list it is inside.
///
/// When the list ends, its members move to the tree as one run.
#[derive(Default)]
struct Stacks {
    exprs: Vec<ExprId>,
    arms: Vec<Arm>,
    guarded: Vec<Guarded>,
    fields: Vec<Field>,
    names: Vec<Name>,
    parts: Vec<StringPart>,
    statements: Vec<Written>,
    types: Vec<TypeId>,
}

impl Stacks {
    /// The marks let the parser go back to where a rejected line began.
    const fn marks(&self) -> Marks {
        Marks {
            exprs: self.exprs.len(),
            arms: self.arms.len(),
            guarded: self.guarded.len(),
            fields: self.fields.len(),
            names: self.names.len(),
            parts: self.parts.len(),
            statements: self.statements.len(),
            types: self.types.len(),
        }
    }

    fn truncate(&mut self, marks: Marks) {
        self.types.truncate(marks.types);
        self.exprs.truncate(marks.exprs);
        self.arms.truncate(marks.arms);
        self.guarded.truncate(marks.guarded);
        self.fields.truncate(marks.fields);
        self.names.truncate(marks.names);
        self.parts.truncate(marks.parts);
        self.statements.truncate(marks.statements);
    }
}

#[derive(Clone, Copy, Debug)]
struct Marks {
    exprs: usize,
    arms: usize,
    guarded: usize,
    fields: usize,
    names: usize,
    parts: usize,
    statements: usize,
    types: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Empty {
    Allowed,
    Refused,
}

#[derive(Clone, Copy, Debug)]
struct Listed<T> {
    items: T,
    trailing: bool,
}

fn finish<T: Pooled>(tree: &mut Tree, stack: &mut Vec<T>, mark: usize) -> Run<T> {
    let run = tree.run(&stack[mark..]);
    stack.truncate(mark);
    run
}

fn one_tuple(span: Span, member: Option<&str>) -> SyntaxError {
    let alone = member.map(|member| format!("({member})"));
    SyntaxError::late(
        LateCheck::OneMemberTuple,
        span,
        faun_diagnostics::syntax::expressions::tuple_of_one(alone.as_deref()),
    )
}

const fn name(token: Token) -> Name {
    Name(token.span())
}

const fn numeral(token: Token) -> Numeral {
    Numeral {
        span: token.span(),
        kind: match token.kind {
            Kind::Char => NumeralKind::Character,
            Kind::Decimal => NumeralKind::Decimal,
            _ => NumeralKind::Number,
        },
    }
}
