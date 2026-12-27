//! A recursive-descent parser for the grammar in `grammar.ebnf`.
//!
//! Each grammar rule is a method of [`Parser`]. The `ebnf` tests check that the
//! next token is always enough to choose between rules.
//!
//! In this module, a line is one item of a file, such as `f(x) -> x + 1`, or
//! one statement of a block. It can span several rows of text, and a row can
//! contain several lines. A body with several lines is in parentheses, which
//! makes it a single expression.
//!
//! The parser reads the parts of a line, [`lines`](super::lines) converts it to
//! an item and [`patterns`](super::patterns) converts expressions to patterns.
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
    Arm, Expr, ExprId, ExprKind, Field, Guarded, Name, Pooled, Run, Span, StringPart, Tree, TypeId,
};
use super::code::{Code, short};
use super::error::{LateCheck, SyntaxError};
use super::joints::Joints;
use super::lex::{Kind, Token};
use super::lines::ItemBuilder;
use super::mistakes::Unexpected;
use super::patterns::{Patterns, Written};
use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::tokens as token_errors;
use recovery::Enclosing;

type Parsed<T> = Result<T, SyntaxError>;

/// How deeply expressions, patterns and types can nest.
///
/// The passes that read the tree are recursive, and could overflow the stack on
/// a deeper one. Real code nests fewer than 20 levels.
pub const DEEPEST: u32 = 1000;

pub(crate) fn parse(tokens: &[Token], source: &str) -> File {
    // Limit the initial allocation even if a large file fails on its first line.
    let count = tokens.len().min(32_768);
    let mut parser = Parser {
        tokens,
        source,
        at: 0,
        line: 0,
        current: tokens[0],
        expected: Vec::new(),
        errors: Vec::new(),
        tree: Tree::for_tokens(count),
        stacks: Stacks::default(),
        joints: Joints::default(),
        depth: Depth::default(),
    };
    let mut items = Vec::with_capacity(count / 32);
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
    /// Errors from lines that could not be parsed.
    pub(crate) errors: Vec<SyntaxError>,
    /// The error of the first line that was parsed but isn't a valid item, such
    /// as `f() -> 1`, which has no parameter. Reported only if `errors` is empty.
    pub(crate) first_item_error: Option<SyntaxError>,
    pub(crate) joints: Joints,
}

struct Parser<'a> {
    tokens: &'a [Token],
    source: &'a str,
    at: usize,
    /// The index of the first token of the line being parsed, in a file or a
    /// method block.
    line: usize,
    /// The token at `at`. Copying it here makes `peek` faster.
    current: Token,
    /// The tokens that could come next, for an error to list.
    expected: Vec<&'static str>,
    errors: Vec<SyntaxError>,
    tree: Tree,
    stacks: Stacks,
    joints: Joints,
    depth: Depth,
}

/// How deeply the current expression is nested. In `f(x).g().h()`, each `.` puts
/// what came before it one level deeper in the tree. `reached` is the depth of
/// the deepest part so far, and each `.` adds one.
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

    /// Whether the next token is the first on its row. Used for errors, and to
    /// reject a `return` at the start of a line.
    fn breaks_line(&self) -> bool {
        self.current.begins_line(self.source)
    }

    /// Whether another line of a block or another arm follows. Records a joint if
    /// it is on the same row.
    fn begins_next_line(&mut self) -> bool {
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

    /// Records that `what` could come next, for an error to list.
    fn note(&mut self, what: &'static str) {
        if !self.expected.contains(&what) {
            self.expected.push(what);
        }
    }

    /// Parses items with commas between them, and allows one after the last.
    fn listed(
        &mut self,
        empty: Empty,
        begins: fn(Kind) -> bool,
        what: &'static str,
        mut item: impl FnMut(&mut Self) -> Parsed<()>,
    ) -> Parsed<Listed<usize>> {
        let mut count = 0;
        while empty == Empty::Rejected && count == 0 || begins(self.peek()) {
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

    /// Parses something one level deeper than the current expression.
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

    /// Adds a level around what was just parsed, such as the `f(x)` in `f(x).g()`.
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

    /// Returns an error at the next token.
    fn here(&self, message: Message) -> SyntaxError {
        SyntaxError::new(self.current.span(), message)
    }

    /// Returns the error for a next token that can't be there.
    #[cold]
    fn fail(&self) -> SyntaxError {
        self.unexpected().error()
    }

    fn unexpected(&self) -> Unexpected<'_> {
        Unexpected {
            code: self.code(),
            at: self.at,
            expected: &self.expected,
        }
    }

    const fn code(&self) -> Code<'_> {
        Code {
            tokens: self.tokens,
            source: self.source,
            line: self.line,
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

    fn add(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.tree.add(Expr { span, kind })
    }

    fn atom(&mut self, token: Token, kind: ExprKind) -> ExprId {
        self.add(token.span(), kind)
    }
}

/// The elements of the lists being parsed. A list inside another adds its
/// elements after the outer list's, and [`finish`] moves them to the tree.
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
    /// Returns the current lengths, to drop what a line added if it fails.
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
    Rejected,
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
