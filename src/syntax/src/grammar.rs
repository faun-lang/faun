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
pub use expressions::{ExpressionParser, Infix, expression};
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

/// Read the initial imports and exports. Return the index of the next token.
/// On malformed directives the caller can run the full parser for diagnostics.
///
/// # Panics
/// The tokens must come from lexing this source.
#[must_use]
pub fn module_header(source: &str, tokens: &[Token]) -> Option<(Module, usize)> {
    use super::ast::Item;
    let mut parser = Parser::new(tokens, source, 0);
    let mut items = Vec::new();
    loop {
        items.push(match parser.peek() {
            Kind::KwImport => Item::Import(parser.import().ok()?),
            Kind::KwExport => Item::Exports(parser.exports().ok()?),
            _ => break,
        });
    }
    parser.errors.is_empty().then_some((
        Module {
            items,
            tree: parser.tree,
        },
        parser.at,
    ))
}

pub(crate) fn parse(tokens: &[Token], source: &str) -> File {
    parse_batches(tokens, source, usize::MAX, std::iter::empty(), |_| {})
}

pub(crate) fn parse_batches(
    tokens: &[Token],
    source: &str,
    limit: usize,
    checked: impl Iterator<Item = std::ops::Range<usize>>,
    mut visit: impl FnMut(&Module),
) -> File {
    // Limit the initial allocation even if a large file fails on its first line.
    let count = tokens.len().min(262_144).min(limit);
    let mut parser = Parser::new(tokens, source, count);
    let mut module = Module {
        items: Vec::with_capacity(count / 12),
        tree: Tree::default(),
    };
    let mut checked = checked.peekable();
    parser.skip_checked(&mut checked);
    let mut start = parser.at;
    let mut builder = ItemBuilder::new(source);
    parser.lines(Enclosing::File, |parser, read| {
        let item = builder.item(&mut parser.tree, read);
        module.items.push(item);
        // Keep each signature with its clauses, including adjacent clauses
        // with the same name. Only the next definition can start a new batch.
        if parser.at - start >= limit
            && let super::ast::Item::Clause(clause) = item
            && parser.current.text(source) != clause.name.text(source)
        {
            std::mem::swap(&mut module.tree, &mut parser.tree);
            visit(&module);
            module.items.clear();
            module.tree.clear();
            std::mem::swap(&mut module.tree, &mut parser.tree);
            start = parser.at;
        }
        parser.skip_checked(&mut checked);
    });
    module.tree = parser.tree;
    if parser.errors.len() >= ERRORS_SHOWN {
        parser.errors.truncate(ERRORS_SHOWN);
        token_errors::note_reading_stopped(&mut parser.errors[0].message);
    }
    File {
        module,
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

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token], source: &'a str, count: usize) -> Self {
        Self {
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
        }
    }

    const fn peek(&self) -> Kind {
        self.current.kind
    }

    fn skip_checked(
        &mut self,
        checked: &mut std::iter::Peekable<impl Iterator<Item = std::ops::Range<usize>>>,
    ) {
        while let Some(range) = checked.next_if(|range| range.start == self.at) {
            self.seek(range.end);
        }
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

    /// The last token consumed by a nonempty rule.
    const fn last_span(&self) -> Span {
        self.tokens[self.at - 1].span()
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

    /// Returns whether the list ended with a trailing comma.
    fn listed(
        &mut self,
        empty: Empty,
        begins: impl Fn(Kind) -> bool,
        what: &'static str,
        mut item: impl FnMut(&mut Self) -> Parsed<()>,
    ) -> Parsed<bool> {
        let mut trailing = false;
        while (!trailing && empty == Empty::Rejected) || begins(self.peek()) {
            item(self)?;
            if self.eat(Kind::Comma).is_none() {
                self.note("`,`");
                return Ok(false);
            }
            trailing = true;
        }
        self.note(what);
        Ok(trailing)
    }

    fn stacked<T: Pooled>(
        &mut self,
        stack: fn(&mut Stacks) -> &mut Vec<T>,
        empty: Empty,
        begins: impl Fn(Kind) -> bool,
        what: &'static str,
        item: impl Fn(&mut Self) -> Parsed<T>,
    ) -> Parsed<(Run<T>, bool)> {
        let mark = stack(&mut self.stacks).len();
        let trailing = self.listed(empty, begins, what, |parser| {
            let value = item(parser)?;
            stack(&mut parser.stacks).push(value);
            Ok(())
        })?;
        Ok((
            finish(&mut self.tree, stack(&mut self.stacks), mark),
            trailing,
        ))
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

    #[inline]
    fn add(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.tree.add(Expr { span, kind })
    }

    fn atom(&mut self, token: Token, kind: ExprKind) -> ExprId {
        self.add(token.span(), kind)
    }
}

// Recovery must restore every stack, including stacks added for new rules.
macro_rules! stacks {
    ($($field:ident: $ty:ty),* $(,)?) => {
        #[derive(Default)]
        struct Stacks { $($field: Vec<$ty>,)* }
        struct Marks { $($field: usize,)* }

        impl Stacks {
            const fn marks(&self) -> Marks {
                Marks { $($field: self.$field.len(),)* }
            }

            fn truncate(&mut self, marks: Marks) {
                $(self.$field.truncate(marks.$field);)*
            }
        }
    };
}

stacks! {
    exprs: ExprId,
    arms: Arm,
    guarded: Guarded,
    fields: Field,
    names: Name,
    parts: StringPart,
    statements: Written,
    types: TypeId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Empty {
    Allowed,
    Rejected,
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
