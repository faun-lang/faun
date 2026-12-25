//! A recursive-descent parser for the grammar in `grammar.ebnf`.
//!
//! A file is a sequence of lines, and each line is one item. The token after
//! a line's leading name and arguments decides what the line is.
//! [`lines`](super::lines) makes an item of each, and
//! [`patterns`](super::patterns) makes patterns of the expressions that turn
//! out to be some. A
//! body of several lines is a block, `(` … `)`, parsed as an expression. The
//! next token decides every choice, and the `ebnf` tests check that the
//! grammar is LL(1). Each grammar rule is a method here.
//!
//! Parsing resumes at the line after an error, so one run finds them all.

use super::ast::Module;
use super::ast::{
    Arm, Arrow, BinaryOp, Bound, Constraint, ConstructorDecl, Dependency, Export, ExportsDecl,
    Exposure, Expr, ExprId, ExprKind, Field, Guarded, HeaderDecl, HeaderField, HeaderKind,
    HeaderValue, ImportDecl, Imported, Name, Numeral, NumeralKind, Pattern, Pooled, Results, Run,
    Span, Statement, StringPart, Tree, Type, TypeField, TypeId, UnaryOp, WrittenArrow,
};
use super::block_line::{BlockLine, arrow_parameters};
use super::discarded::discarded;
use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};
use super::lines::{ItemBuilder, Line, MethodBlock, Read, Typed, WhereList};
use super::nearby::{is_short, short};
use super::patterns::{Patterns, Taker, Written};
use super::placement;
use super::unexpected::Unexpected;
use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::conditions::{self, Case, NestedIf, OnlyBranch};
use faun_diagnostics::syntax::definitions::{self, MisplacedStar, NamedFunction, RowKind};
use faun_diagnostics::syntax::expressions::{self, Ordering, RangeEnd, SectionLambda};
use faun_diagnostics::syntax::literals::{self, Padding};
use faun_diagnostics::syntax::{blocks, foreign, tokens as token_errors};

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
        joints: Vec::new(),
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
    /// Lines that could not be read.
    pub(crate) errors: Vec<SyntaxError>,
    /// The first line that was read and is no item, which matters only where
    /// `errors` is empty.
    pub(crate) first_item_error: Option<SyntaxError>,
    pub(crate) joints: Vec<Joint>,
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
    joints: Vec<Joint>,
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

/// Where a line follows another on the same row. What another language would
/// write there, `let x = 1` or `f x`, reads as two lines, and an error after
/// it is most likely that one mistake.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Joint {
    /// The index of the second line's first token.
    pub(crate) at: usize,
    /// The index of the first token of the item the first line is in.
    line: usize,
    /// Whether the second line turned out to be a binding or an early return,
    /// which no mistaken half of a line does.
    is_meant: bool,
}

impl Joint {
    /// The mistake here that `error` follows from, if a known one.
    pub(crate) fn mistake(
        self,
        error: &SyntaxError,
        tokens: &[Token],
        source: &str,
    ) -> Option<SyntaxError> {
        let unexpected = Unexpected {
            tokens,
            line: self.line,
            at: self.at,
            source,
            expected: &["a new line"],
        };
        let mut mistake = unexpected.mistake()?;
        mistake.late = error.late;
        Some(mistake)
    }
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

struct ReadSignature<P> {
    parameters: P,
    arrow: Option<WrittenArrow>,
    result: TypeId,
}

struct Infix {
    level: u8,
    op: BinaryOp,
}

impl Infix {
    const fn new(level: u8, op: BinaryOp) -> Self {
        Self { level, op }
    }
}

/// Without parentheses, `^` may not appear next to `|` or `&`.
///
/// Without parentheses, a shift may not appear next to arithmetic, `&`, `|`,
/// `^` or another shift. A shift takes one operand on its right.
const fn infix(kind: Kind) -> Option<Infix> {
    Some(match kind {
        Kind::Bar => Infix::new(OR, BinaryOp::Or),
        Kind::Caret => Infix::new(OR, BinaryOp::Xor),
        Kind::Amp => Infix::new(AND, BinaryOp::And),
        Kind::EqEq => Infix::new(5, BinaryOp::Equal),
        Kind::Ne => Infix::new(5, BinaryOp::NotEqual),
        Kind::Lt => Infix::new(5, BinaryOp::Less),
        Kind::Le => Infix::new(5, BinaryOp::LessEqual),
        Kind::Gt => Infix::new(5, BinaryOp::Greater),
        Kind::Ge => Infix::new(5, BinaryOp::GreaterEqual),
        Kind::Shl => Infix::new(SHIFT, BinaryOp::ShiftLeft),
        Kind::Shr => Infix::new(SHIFT, BinaryOp::ShiftRight),
        Kind::Plus => Infix::new(7, BinaryOp::Add),
        Kind::Minus => Infix::new(7, BinaryOp::Subtract),
        Kind::Slash => Infix::new(8, BinaryOp::Divide),
        Kind::Percent => Infix::new(8, BinaryOp::Remainder),
        Kind::Star => Infix::new(8, BinaryOp::Multiply),
        _ => return None,
    })
}

/// How tightly an infix operator binds, `is` among them.
#[cfg(test)]
pub(super) const fn precedence(kind: Kind) -> Option<u8> {
    match (kind, infix(kind)) {
        (Kind::KwIs, _) => Some(IS),
        (_, Some(infix)) => Some(infix.level),
        (_, None) => None,
    }
}

/// `^` binds at this strength on its left.
const OR: u8 = 1;

/// `^` binds at this strength on its right.
const AND: u8 = 3;

/// A shift binds looser than arithmetic only so that arithmetic on its left
/// meets it in one loop, which rejects the two together.
const SHIFT: u8 = 6;

const IS: u8 = 4;

pub(crate) const fn can_begin_expr(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Minus
            | Kind::Bang
            | Kind::EqEq
            | Kind::Number
            | Kind::Char
            | Kind::Decimal
            | Kind::Wild
            | Kind::StrStart
            | Kind::LBracket
            | Kind::LBrace
            | Kind::LParen
            | Kind::TypeIdent
            | Kind::Ident
            | Kind::EffectIdent
            | Kind::KwIf
    )
}

struct Row {
    kind: RowKind,
    begins: fn(Kind) -> bool,
    member: &'static str,
    member_start: MemberStart,
    close: Kind,
    closing: &'static str,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StarPosition {
    AtEnd,
    BeforeMember,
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

const fn can_begin_type(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::TypeIdent | Kind::Ident | Kind::Wild | Kind::LParen | Kind::LBracket | Kind::LBrace
    )
}

pub(crate) const fn is_name(kind: Kind) -> bool {
    matches!(kind, Kind::Ident | Kind::EffectIdent | Kind::TypeIdent)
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
        let follows = can_begin_expr(self.peek());
        if follows {
            self.join_lines();
        }
        follows
    }

    fn join_lines(&mut self) {
        if self.joints.last().is_none_or(|last| last.at != self.at) {
            self.joints.push(Joint {
                at: self.at,
                line: self.line,
                is_meant: false,
            });
        }
    }

    /// Marks the joint before the line that began at `start`, if there is one.
    fn mark_meant(&mut self, start: usize) {
        if let Ok(joint) = self.joints.binary_search_by_key(&start, |joint| joint.at) {
            self.joints[joint].is_meant = true;
        }
    }

    /// The index of the first token on the row of the token at `at`.
    fn row_start(&self, at: usize) -> usize {
        (0..=at)
            .rev()
            .find(|&at| self.tokens[at].begins_line(self.source))
            .unwrap_or(0)
    }

    fn row_column(&self, at: usize) -> usize {
        self.unexpected().column(self.row_start(at))
    }

    /// Reports the first mistake where two lines meet on the row of `error`,
    /// up to it, or else `error`. A token that cannot be read is a mistake of
    /// its own.
    fn mistake_on_row(&self, error: SyntaxError) -> SyntaxError {
        if error.late == Some(LateCheck::Depth) {
            return error;
        }
        // A discarded name is itself the mistake, with the joint after it.
        let last = if error.late == Some(LateCheck::DiscardedValue) {
            self.current.start
        } else {
            error.span.start
        };
        let after = self.tokens.partition_point(|token| token.start <= last);
        let at = after.saturating_sub(1);
        if self.tokens[at].kind == Kind::Error {
            return error;
        }
        let row = self.row_start(at);
        let from = self.joints.partition_point(|joint| joint.at <= row);
        self.joints[from..]
            .iter()
            .take_while(|joint| joint.at < after)
            .filter(|joint| !joint.is_meant)
            .find_map(|joint| joint.mistake(&error, self.tokens, self.source))
            .unwrap_or(error)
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

    fn lines(&mut self, enclosing: Enclosing, each: impl FnMut(&mut Self, Read)) {
        let outer = self.line;
        self.lines_until_end(enclosing, each);
        self.line = outer;
    }

    fn lines_until_end(&mut self, enclosing: Enclosing, mut each: impl FnMut(&mut Self, Read)) {
        let mut failed_column = None;
        let mut failures = 0;
        loop {
            match self.peek() {
                Kind::Eof => return,
                Kind::RParen if enclosing == Enclosing::MethodBlock => return,
                _ => {}
            }
            let start = self.at;
            self.line = start;
            let marks = self.stacks.marks();
            // Lines indented below a failed one are most likely its own, and
            // what is wrong with them follows from its error. In a file, so
            // are those indented as much as one that is itself indented.
            let follows_failure = failed_column.is_some_and(|failed| {
                let column = self.row_column(start);
                column > failed || column == failed && column > 0 && enclosing == Enclosing::File
            });
            let line = self
                .line()
                .and_then(|line| self.line_end(enclosing).map(|()| line));
            let line = match line {
                Ok(line) => {
                    if !follows_failure {
                        failed_column = None;
                    }
                    Some(line)
                }
                Err(error) => {
                    failures += 1;
                    if !follows_failure {
                        failed_column = Some(self.row_column(start));
                        self.report(error);
                    }
                    self.recover(start, marks, failures, enclosing);
                    None
                }
            };
            let span = self.written_since(start);
            each(self, Read { line, span });
        }
    }

    fn report(&mut self, error: SyntaxError) {
        let mistake = self.mistake_on_row(error);
        // The lines of an unclosed block are read again as the file's own.
        self.errors.retain(|earlier| earlier.span != mistake.span);
        if !self.follows_on_row(&mistake) {
            self.errors.push(mistake);
        }
    }

    /// Whether the row of `error` failed before it, and a bracket that no
    /// longer pairs then ended the item it was in.
    fn follows_on_row(&self, error: &SyntaxError) -> bool {
        self.errors.last().is_some_and(|last| {
            let between = Span {
                start: last.span.start,
                end: error.span.start,
            };
            between.start < between.end && !between.text(self.source).contains('\n')
        })
    }

    /// Past [`ERRORS_SHOWN`] failures, the parse no longer follows what was
    /// meant, and each failure costs as much as the text before it.
    fn recover(&mut self, start: usize, marks: Marks, failures: usize, enclosing: Enclosing) {
        if failures.max(self.errors.len()) >= ERRORS_SHOWN {
            self.seek(self.tokens.len() - 1);
            return;
        }
        // Skipping from the line's start also skips the rest of any block the
        // error is in.
        self.seek(start);
        self.stacks.truncate(marks);
        self.pass_line(enclosing);
    }

    fn written_since(&self, start: usize) -> Span {
        let first = self.tokens[start].span();
        self.at
            .checked_sub(1)
            .filter(|&last| last >= start)
            .map_or(first, |last| first.through(self.tokens[last].span()))
    }

    /// A line ends where the next token cannot continue it.
    fn line_end(&mut self, enclosing: Enclosing) -> Parsed<()> {
        match self.peek() {
            Kind::Eof => Ok(()),
            Kind::RParen if enclosing == Enclosing::MethodBlock => Ok(()),
            _ if self.breaks_line() => Ok(()),
            kind if begins_item(kind) && kind != Kind::LParen => {
                self.join_lines();
                Ok(())
            }
            _ => {
                self.note("a new line");
                if enclosing == Enclosing::MethodBlock {
                    self.note("`)`");
                }
                Err(self.fail())
            }
        }
    }

    /// Skips to the next token at the line's depth that begins a line and
    /// could begin an item, past the lines that go on with the failed one.
    fn pass_line(&mut self, enclosing: Enclosing) {
        let start = self.at;
        let mut depth = 0_usize;
        let mut first_break = None;
        loop {
            if self.at > start && self.breaks_line() && begins_item(self.peek()) {
                if depth == 0 {
                    return;
                }
                if enclosing == Enclosing::File {
                    first_break.get_or_insert(self.at);
                }
            }
            match self.peek() {
                Kind::Eof => {
                    // An unclosed delimiter should not hide later definitions.
                    if depth > 0
                        && let Some(at) = first_break
                    {
                        self.seek(at);
                    }
                    return;
                }
                Kind::RParen if depth == 0 && enclosing == Enclosing::MethodBlock => return,
                Kind::LParen | Kind::CallParen | Kind::LBracket | Kind::LBrace => {
                    depth += 1;
                }
                Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.bump();
        }
    }

    fn line(&mut self) -> Parsed<Line> {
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
        match self.peek() {
            Kind::Colon => {
                self.no_colon_before_body(head)?;
                self.bump();
                let typed = self.typed()?;
                self.no_value_after(head)?;
                Ok(Line::Typed(head, typed))
            }
            Kind::KwIf | Kind::Arrow => self.clause(head),
            Kind::Eq => {
                self.bump();
                self.no_lambda_as_value(head)?;
                let value = self.expr()?;
                self.no_binding_after()?;
                self.no_arrow_after(head, value)?;
                Ok(Line::Value { head, value })
            }
            // `a.add : …` on its own line is a constraint after a line that
            // did not end with `&`.
            Kind::Dot
                if matches!(self.tree[head].kind, ExprKind::Name(_))
                    && matches!(self.tokens[self.at + 1..], [_, after, ..] if after.kind == Kind::Colon) =>
            {
                let constraint = self.tree[head]
                    .span
                    .through(self.tokens[self.at + 1].span());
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

    fn head(&mut self) -> Parsed<ExprId> {
        let token = self.bump();
        let head = self.atom(token, ExprKind::Name(name(token)));
        if self.peek() != Kind::CallParen {
            return Ok(head);
        }
        let Spanned {
            value: arguments,
            span: end,
        } = self.arguments()?;
        Ok(self.add(token.span().through(end), ExprKind::Call(head, arguments)))
    }

    /// An indented line is taken for one of a body above it, whose
    /// parentheses are missing.
    fn defines_nothing(&self, head: ExprId) -> SyntaxError {
        let Expr { span, kind } = self.tree[head];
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
        let message = match kind {
            _ if asserted.is_some() => asserted.unwrap_or_else(definitions::call_defines_nothing),
            _ if is_indented => definitions::indented_line_defines_nothing(),
            ExprKind::Name(name) if self.peek() == Kind::LParen => {
                definitions::name_above_parenthesis(name.text(self.source))
            }
            ExprKind::Name(name) if self.peek() != Kind::Dot => {
                definitions::name_defines_nothing(name.text(self.source))
            }
            _ => definitions::call_defines_nothing(),
        };
        SyntaxError::new(span, message)
    }

    /// `f(x)` above the lines of its body, with no `->` between them.
    fn body_below(&self, head: ExprId) -> Option<Message> {
        let ExprKind::Call(_, parameters) = self.tree[head].kind else {
            return None;
        };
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
            .then(|| foreign::function_without_arrow(self.tree[head].span.text(self.source)))
    }

    /// Every line begins with a keyword, a type's name, or the name it
    /// defines.
    fn no_head(&self) -> SyntaxError {
        let token = self.current;
        let error = self.unexpected();
        if !can_begin_expr(token.kind) {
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
                Ok(Line::Typed(head, self.typed()?))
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
    fn value_as_type(&self, head: ExprId) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[head].kind else {
            return None;
        };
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
    fn clause(&mut self, head: ExprId) -> Parsed<Line> {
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

    /// Implements `guards`. Conditions are tried in order, and `else` is the
    /// result where none holds.
    fn guards(&mut self, case: Case) -> Parsed<Results> {
        let mark = self.stacks.guarded.len();
        while self.eat(Kind::KwIf).is_some() {
            let condition = self.condition()?;
            let result = self.guarded_result(case)?;
            self.stacks.guarded.push(Guarded { condition, result });
        }
        let otherwise = if let Some(keyword) = self.eat(Kind::KwElse) {
            Some(self.last_result(keyword, case)?)
        } else {
            self.note("`else`");
            None
        };
        Ok(Results {
            guarded: finish(&mut self.tree, &mut self.stacks.guarded, mark),
            otherwise,
        })
    }

    fn condition(&mut self) -> Parsed<ExprId> {
        self.not_if(NestedIf::Operand)?;
        self.expr()
    }

    /// The whole of an `if` that cannot stand where it is, parsed only to be
    /// shown in its error.
    fn misplaced_if(&mut self, place: NestedIf) -> SyntaxError {
        let keyword = self.current.span();
        let whole = self.nested(Self::if_).ok();
        let place = match whole.map(|whole| self.tree[whole].kind) {
            Some(ExprKind::If { condition, .. })
                if place == NestedIf::AfterArmThen
                    && placement::takes_step(&self.tree, condition, self.source) =>
            {
                NestedIf::AfterArmThenWithStep
            }
            _ => place,
        };
        let written = whole
            .map(|whole| self.tree[whole].span.text(self.source))
            .filter(|written| is_short(written));
        SyntaxError::new(keyword, conditions::if_needs_parentheses(place, written))
    }

    /// An unfinished `if` inside another's result would take the conditions
    /// on the lines below.
    fn not_if(&mut self, place: NestedIf) -> Parsed<()> {
        if self.peek() != Kind::KwIf {
            return Ok(());
        }
        Err(self.misplaced_if(place))
    }

    fn guarded_result(&mut self, case: Case) -> Parsed<ExprId> {
        match self.peek() {
            Kind::KwReturn => {
                let written = self.unexpected().early_return_here();
                Err(self.here(conditions::condition_with_return(case, written)))
            }
            Kind::Arrow => {
                let written = self.unexpected().condition_with_then();
                Err(self.here(conditions::condition_with_arrow(written.as_deref())))
            }
            _ => {
                self.expect(Kind::KwThen, "`then`")?;
                self.not_if(NestedIf::AfterThen)?;
                self.expr()
            }
        }
    }

    fn last_result(&mut self, otherwise: Token, case: Case) -> Parsed<ExprId> {
        match self.peek() {
            Kind::KwReturn => {
                let written = self.unexpected().early_return_of_else();
                Err(self.here(conditions::else_with_return(case, written.as_deref())))
            }
            Kind::KwIf => Err(SyntaxError::new(
                otherwise.span().through(self.current.span()),
                conditions::if_after_else(),
            )),
            _ => self.expr(),
        }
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

    /// `f = |x| …`, where only a function has a name.
    fn no_lambda_as_value(&mut self, head: ExprId) -> Parsed<()> {
        if self.peek() != Kind::Bar || !matches!(self.tree[head].kind, ExprKind::Name(_)) {
            return Ok(());
        }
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
            name: self.tree[head].span.text(self.source),
            parameters: parameters.text(self.source),
            body: is_short(written).then_some(written),
        };
        let message = (self.unexpected()).function_as_value(function, parameters, body);
        Err(SyntaxError::new(parameters, message))
    }

    /// `f = (a, b) -> …`, as another language's lambda.
    fn no_arrow_after(&self, head: ExprId, value: ExprId) -> Parsed<()> {
        if self.peek() != Kind::Arrow || !matches!(self.tree[head].kind, ExprKind::Name(_)) {
            return Ok(());
        }
        let Some(written) = arrow_parameters(&self.tree, value, self.source) else {
            return Ok(());
        };
        let nearby = self.unexpected();
        let first = self.at + 1;
        let body = nearby.value_after(self.at);
        let function = NamedFunction {
            name: self.tree[head].span.text(self.source),
            parameters: &written,
            body: body.as_deref(),
        };
        let parameters = self.tree[value].span;
        let body = nearby
            .expression_end(first)
            .and_then(|last| nearby.span_of(first, last))
            .unwrap_or_default();
        let message = nearby.function_as_value(function, parameters, body);
        Err(SyntaxError::new(parameters, message))
    }

    /// `f(x):` above the lines of its body.
    fn no_colon_before_body(&self, head: ExprId) -> Parsed<()> {
        let is_function = matches!(self.tree[head].kind, ExprKind::Call(..));
        if !is_function || !self.tokens[self.at + 1].begins_line(self.source) {
            return Ok(());
        }
        let head = self.tree[head].span.text(self.source);
        Err(self.here(foreign::function_with_mark(":", head, None)))
    }

    fn no_value_after(&self, head: ExprId) -> Parsed<()> {
        if self.peek() != Kind::Eq || !matches!(self.tree[head].kind, ExprKind::Name(_)) {
            return Ok(());
        }
        let name = self.tree[head].span.text(self.source);
        let value = self.unexpected().value_after(self.at);
        Err(self.here(definitions::signature_with_value(name, value.as_deref())))
    }

    /// After a leading `if` and its condition, `return` makes the line an
    /// early return, and any other token makes it a choice.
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

    fn return_expr(&mut self) -> Parsed<ExprId> {
        let keyword = self.expect(Kind::KwReturn, "`return`")?;
        self.not_if(NestedIf::AfterReturn)?;
        let value = self.expr()?;
        let span = keyword.span().through(self.tree[value].span);
        Ok(self.add(span, ExprKind::Return(value)))
    }

    fn no_expect_in_a_block(&self) -> Parsed<()> {
        if self.peek() != Kind::KwExpect {
            return Ok(());
        }
        let condition = self.unexpected().value_after(self.at);
        Err(self.here(blocks::expect_in_block(condition.as_deref())))
    }

    fn no_module_line_in_a_block(&self) -> Parsed<()> {
        if !matches!(self.peek(), Kind::KwImport | Kind::KwExport) {
            return Ok(());
        }
        let keyword = self.current.text(self.source);
        Err(self.here(blocks::module_line_in_block(keyword)))
    }

    /// A ternary that begins a line takes no `=`, since nothing is bound to
    /// one, and no `else`, which would read as the ternary's own.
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

    fn statement_after(&mut self, value: ExprId) -> Parsed<Written> {
        if self.eat(Kind::Eq).is_some() {
            self.no_lambda_as_value(value)?;
            let bound = self.expr()?;
            self.no_arrow_after(value, bound)?;
            if self.peek() == Kind::KwElse {
                return Err(self.binding_with_else(value, bound));
            }
            return Ok(Written::Binding {
                pattern: value,
                value: bound,
            });
        }
        if self.eat(Kind::KwElse).is_some() {
            if can_begin_expr(self.peek()) {
                let written = match self.peek() {
                    Kind::LParen => Some("return ( … )".to_owned()),
                    _ => (self.unexpected().operand_from(self.at))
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

    fn binding_with_else(&self, pattern: ExprId, value: ExprId) -> SyntaxError {
        let [pattern_text, value_text] =
            [pattern, value].map(|part| self.tree[part].span.text(self.source));
        let is_name = matches!(self.tree[pattern].kind, ExprKind::Name(name)
            if !name.is_capitalised(self.source));
        let is_long = pattern_text.contains('\n') || value_text.contains('\n');
        self.here(if is_name || is_long {
            blocks::binding_with_else()
        } else {
            let early_return = self.unexpected().return_after(self.at);
            blocks::pattern_with_else(pattern_text, value_text, early_return)
        })
    }

    fn package(&mut self) -> Parsed<HeaderDecl> {
        let start = self.bump();
        self.expect(Kind::LBrace, "`{`")?;
        let fields = self
            .separated(
                Empty::Allowed,
                |kind| kind == Kind::Ident,
                "a name",
                Self::header_field,
            )?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(HeaderDecl {
            span: start.span().through(close.span()),
            kind: HeaderKind::Package,
            fields: self.tree.run(&fields),
        })
    }

    fn header_field(&mut self) -> Parsed<HeaderField> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let Spanned { value, span: close } = if self.eat(Kind::LBrace).is_some() {
            let dependencies = self
                .separated(
                    Empty::Allowed,
                    |kind| kind == Kind::Ident,
                    "a name",
                    Self::dependency,
                )?
                .items;
            let close = self.expect(Kind::RBrace, "`}`")?;
            Spanned::new(
                HeaderValue::Packages(self.tree.run(&dependencies)),
                close.span(),
            )
        } else {
            self.note("`{`");
            let Spanned {
                value: text,
                span: close,
            } = self.text("a string")?;
            Spanned::new(HeaderValue::Text(text), close)
        };
        Ok(HeaderField {
            span: named.span().through(close),
            name: name(named),
            value,
        })
    }

    fn dependency(&mut self) -> Parsed<Dependency> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let Spanned {
            value: path,
            span: close,
        } = self.text("a path")?;
        Ok(Dependency {
            span: named.span().through(close),
            name: name(named),
            path,
        })
    }

    /// The string may not contain interpolations.
    fn text(&mut self, what: &'static str) -> Parsed<Spanned<Run<Span>>> {
        self.expect(Kind::StrStart, what)?;
        let mut text = Vec::new();
        while let Some(part) = self.eat(Kind::StrText) {
            text.push(part.span());
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        Ok(Spanned::new(self.tree.run(&text), close.span()))
    }

    fn import(&mut self) -> Parsed<ImportDecl> {
        let start = self.bump();
        let mut path = vec![name(self.expect(Kind::Ident, "a name")?)];
        while self.eat(Kind::Dot).is_some() {
            path.push(name(self.expect(Kind::Ident, "a name")?));
        }
        let Some(_) = self.eat(Kind::LBrace) else {
            let last = *path.last().expect("an import names at least one module");
            return Ok(ImportDecl {
                span: start.span().through(last.0),
                path: self.tree.run(&path),
                imported: Imported::Module,
            });
        };
        let exposures = self
            .separated(Empty::Allowed, is_name, "a name", |parser| {
                let exported = parser.bump();
                let constructors = parser.constructors()?;
                let local = match parser.eat(Kind::Colon) {
                    Some(_) => parser.any_name()?,
                    None => exported,
                };
                Ok(Exposure {
                    exported: name(exported),
                    local: name(local),
                    constructors,
                })
            })?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(ImportDecl {
            span: start.span().through(close.span()),
            path: self.tree.run(&path),
            imported: Imported::Names(self.tree.run(&exposures)),
        })
    }

    fn exports(&mut self) -> Parsed<ExportsDecl> {
        let start = self.bump();
        self.expect(Kind::LBrace, "`{`")?;
        let exports = self
            .separated(Empty::Allowed, is_name, "a name", |parser| {
                let exported = parser.bump();
                Ok(Export {
                    name: name(exported),
                    constructors: parser.constructors()?,
                })
            })?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(ExportsDecl {
            span: start.span().through(close.span()),
            exports: self.tree.run(&exports),
        })
    }

    /// Whether a type's name is followed by `.*`, naming every constructor.
    fn constructors(&mut self) -> Parsed<bool> {
        if self.eat(Kind::Dot).is_none() {
            return Ok(false);
        }
        self.expect(Kind::Star, "`*`")?;
        Ok(true)
    }

    fn any_name(&mut self) -> Parsed<Token> {
        if is_name(self.peek()) {
            Ok(self.bump())
        } else {
            self.note("a name");
            Err(self.fail())
        }
    }

    fn typed(&mut self) -> Parsed<Typed> {
        let start = self.current.span();
        let ReadSignature {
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

    fn signature(&mut self) -> Parsed<ReadSignature<Run<TypeId>>> {
        let ReadSignature {
            parameters,
            arrow,
            result,
        } = self.function()?;
        Ok(ReadSignature {
            parameters: parameters.unwrap_or_default(),
            arrow,
            result,
        })
    }

    fn types(&mut self) -> Parsed<Run<TypeId>> {
        Ok(self.listed_types()?.items)
    }

    fn listed_types(&mut self) -> Parsed<Listed<Run<TypeId>>> {
        let mark = self.stacks.types.len();
        let Listed { trailing, .. } =
            self.listed(Empty::Refused, can_begin_type, "a type", |parser| {
                let ty = parser.ty()?;
                parser.stacks.types.push(ty);
                Ok(())
            })?;
        Ok(Listed {
            items: finish(&mut self.tree, &mut self.stacks.types, mark),
            trailing,
        })
    }

    /// Constraints are joined by `&`, which no type contains, so the list
    /// ends at the first constraint with no `&` after it.
    fn constraints(&mut self) -> Parsed<WhereList> {
        self.bump();
        let mut constraints = vec![self.constraint()?];
        while self.eat(Kind::Amp).is_some() {
            constraints.push(self.constraint()?);
        }
        if let Some(comma) = self.eat(Kind::Comma) {
            return Err(SyntaxError::new(
                comma.span(),
                definitions::bounds_with_comma(),
            ));
        }
        self.note("`&`");
        self.constrained(&constraints)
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
        let ReadSignature {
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

    fn constrained(&mut self, constraints: &[Constraint]) -> Parsed<WhereList> {
        let end = constraints.last().map(Constraint::span).ok_or_else(|| {
            self.note("a bound");
            self.fail()
        })?;
        Ok(WhereList {
            constraints: self.tree.run(constraints),
            end,
        })
    }

    fn ty(&mut self) -> Parsed<TypeId> {
        let start = self.current.span();
        Ok(match self.nested(Self::function)? {
            ReadSignature {
                parameters: Some(parameters),
                arrow: Some(WrittenArrow { arrow, .. }),
                result,
            } => self.tree.add_type(Type::Function {
                span: start.through(self.tree[result].span()),
                parameters,
                arrow,
                result,
            }),
            ReadSignature { result, .. } => result,
        })
    }

    fn function(&mut self) -> Parsed<ReadSignature<Option<Run<TypeId>>>> {
        let operand = self.type_operand()?;
        let arrow = match self.peek() {
            Kind::Arrow => Arrow::Pure,
            Kind::FatArrow => Arrow::Effect,
            _ => {
                self.note("`->`");
                self.note("`=>`");
                return Ok(ReadSignature {
                    parameters: None,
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
        Ok(ReadSignature {
            parameters: Some(parameters),
            arrow: Some(arrow),
            result: self.alone(result)?,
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
        let star = if members.is_empty() || trailing {
            self.note("`*`");
            self.eat(Kind::Star)
        } else {
            None
        };
        let after =
            if star.is_some() && self.eat(Kind::Comma).is_some() && self.is_member_start(row) {
                self.separated(Empty::Allowed, row.begins, row.member, &mut each)?;
                StarPosition::BeforeMember
            } else {
                StarPosition::AtEnd
            };
        if let Some(error) = self.misplaced_star(row, star, after, &written) {
            return Err(error);
        }
        let close = self.expect(row.close, row.closing)?;
        Ok(ReadRow {
            members,
            open: star.is_some(),
            span: open.span().through(close.span()),
        })
    }

    /// After the `*`, a field's name begins a member only when its `:`
    /// follows, because `{x: A, *r}` names a rest where there is none.
    fn is_member_start(&self, row: &Row) -> bool {
        (row.begins)(self.peek())
            && (matches!(row.member_start, MemberStart::Name)
                || self.tokens[self.at + 1].kind == Kind::Colon)
    }

    fn misplaced_star(
        &self,
        row: &Row,
        star: Option<Token>,
        after: StarPosition,
        written: &[Span],
    ) -> Option<SyntaxError> {
        let here = self.current;
        if star.is_some() && self.tokens[self.at - 1].kind == Kind::Star && is_name(here.kind) {
            return Some(self.here(foreign::row_with_named_rest(
                row.kind,
                here.text(self.source),
            )));
        }
        let at_star = here.kind == Kind::Star;
        let (place, misplaced) = match star {
            Some(star) if after == StarPosition::BeforeMember => {
                (star, MisplacedStar::BeforeMember)
            }
            Some(_) if at_star => (here, MisplacedStar::Second),
            None if at_star => (here, MisplacedStar::WithoutComma),
            _ => return None,
        };
        let members: Vec<&str> = written.iter().map(|span| span.text(self.source)).collect();
        Some(SyntaxError::new(
            place.span(),
            definitions::misplaced_star(row.kind, misplaced, &members),
        ))
    }

    fn type_arguments(&mut self, end: Span) -> Parsed<Spanned<Run<TypeId>>> {
        if self.eat(Kind::CallParen).is_none() {
            return Ok(Spanned::new(Run::empty(), end));
        }
        let arguments = self.types()?;
        let close = self.expect(Kind::RParen, "`)`")?;
        Ok(Spanned::new(arguments, close.span()))
    }

    fn expr(&mut self) -> Parsed<ExprId> {
        self.nested(|parser| match parser.peek() {
            Kind::KwIf => parser.if_(),
            Kind::KwReturn => Err(parser.unconditional_return()),
            _ => parser.binary(0),
        })
    }

    fn unconditional_return(&self) -> SyntaxError {
        let before = self
            .at
            .checked_sub(1)
            .map(|before| self.tokens[before].kind);
        if before == Some(Kind::KwThen)
            && let Some(message) = self.unexpected().return_after_then()
        {
            return self.here(message);
        }
        // The value of a body's own `if` is the body's.
        let begins_body = matches!(before, Some(Kind::Arrow | Kind::LParen))
            || self.unexpected().is_lambda_bar(self.at.saturating_sub(1))
            || matches!(before, Some(Kind::KwThen | Kind::KwElse)) && self.is_in_body_if();
        self.here(if self.breaks_line() || begins_body {
            conditions::return_of_last_value()
        } else {
            conditions::return_needs_condition()
        })
    }

    /// Whether the line is a function whose body is the `if` the token is in.
    fn is_in_body_if(&self) -> bool {
        self.unexpected().opener().is_none()
            && self.tokens[self.line..self.at]
                .windows(2)
                .any(|pair| pair[0].kind == Kind::Arrow && pair[1].kind == Kind::KwIf)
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

    fn binary(&mut self, looser: u8) -> Parsed<ExprId> {
        let left = self.operand()?;
        self.binary_from(left, looser)
    }

    fn binary_from(&mut self, mut left: ExprId, looser: u8) -> Parsed<ExprId> {
        loop {
            if self.peek() == Kind::KwIs && IS > looser {
                left = self.is(left)?;
                continue;
            }
            let Some(Infix { level, op }) = infix(self.peek()).filter(|infix| infix.level > looser)
            else {
                return Ok(left);
            };
            self.wrap()?;
            let token = self.bump();
            let right = self.nested(|parser| match op {
                BinaryOp::Xor => parser.binary(AND),
                // Anything that would continue from the one operand has no
                // order with the shift, and this loop meets it.
                BinaryOp::ShiftLeft | BinaryOp::ShiftRight => parser.operand(),
                _ => parser.binary(level),
            })?;
            self.ordered(left, op, token, right)?;
            let span = self.tree[left].span.through(self.tree[right].span);
            left = self.add(span, ExprKind::Binary { op, left, right });
        }
    }

    /// Whether `left`, `op` and `right` may stand together unparenthesized.
    fn ordered(&self, left: ExprId, op: BinaryOp, token: Token, right: ExprId) -> Parsed<()> {
        // A comparison has no order with another: `a == b == c` could
        // compare a `Bool` either way.
        if let ExprKind::Binary {
            op: before,
            left: first,
            right: second,
        } = self.tree[left].kind
            && !combines_values(before)
            && !combines_values(op)
        {
            return Err(self.unordered(before, op, token, [first, second, right]));
        }
        if let Some(Unordered {
            op: before,
            left: first,
            right: second,
        }) = nearest_unordered(&self.tree, left, op)
        {
            return Err(self.unordered(before, op, token, [first, second, right]));
        }
        if let Some(Unordered {
            op: after,
            left: first,
            right: second,
        }) = leading_unordered(&self.tree, op, right)
        {
            let token = self.token_after(self.tree[first].span.end);
            return Err(self.unordered(op, after, token, [left, first, second]));
        }
        Ok(())
    }

    /// `^` has no order with `&` and `|`, a shift has none with arithmetic,
    /// `&`, `|`, `^` or another shift, and a comparison has none with
    /// another, so they need parentheses.
    fn unordered(
        &self,
        before: BinaryOp,
        op: BinaryOp,
        token: Token,
        operands: [ExprId; 3],
    ) -> SyntaxError {
        let (first, second) = (spelled(before), spelled(op));
        let written = operands.map(|operand| self.tree[operand].span.text(self.source));
        let short = written.iter().all(|text| !text.contains('\n'))
            && written.iter().map(|text| text.len()).sum::<usize>() <= 48;
        let shown = short.then_some(written);
        let compares = !combines_values(before) && !combines_values(op);
        let message = if is_ordering(before) && is_ordering(op) {
            expressions::comparison_of_comparison(first, second, shown)
        } else if compares && (is_ordering(before) || is_ordering(op)) {
            let ordering = if is_ordering(before) {
                Ordering::First
            } else {
                Ordering::Second
            };
            expressions::ordering_beside_equality(first, second, ordering, shown)
        } else if compares {
            expressions::equality_of_equality(first, second, shown)
        } else if before == op && is_shift(op) {
            expressions::repeated_shift(first, shown)
        } else {
            expressions::operators_need_parentheses(first, second, shown)
        };
        SyntaxError::late(LateCheck::Unordered, token.span(), message)
    }

    fn token_after(&self, offset: u32) -> Token {
        let at = self.tokens.partition_point(|token| token.end <= offset);
        self.tokens[at.min(self.tokens.len() - 1)]
    }

    /// The pattern after `is` is one operand, and so are its arms.
    ///
    /// Another `is` or a tighter operator after either is rejected rather
    /// than read as one of the result.
    fn is(&mut self, value: ExprId) -> Parsed<ExprId> {
        self.wrap()?;
        self.bump();
        let written = self.nested(Self::operand)?;
        let start = self.tree[value].span;
        if let ExprKind::Arms(arms) = self.tree[written].kind {
            let span = start.through(self.tree[written].span);
            self.ends_test(span, ["x is (…)", "y"])?;
            return Ok(self.add(span, ExprKind::Match(value, arms)));
        }
        if let Some(arms) = self.arms_within(written) {
            let next = self.token_after(self.tree[arms].span.end);
            let after = Span {
                start: self.tree[arms].span.end,
                end: self.tree[written].span.end,
            };
            let message = conditions::arms_need_parentheses(
                next.text(self.source),
                self.short(start),
                self.short(after),
            );
            return Err(SyntaxError::late(
                LateCheck::ValueAsPattern,
                next.span(),
                message,
            ));
        }
        let next = self.current;
        let pattern = self.patterns().pattern(written)?;
        if next.kind == Kind::KwIs {
            return Err(SyntaxError::late(
                LateCheck::Unordered,
                next.span(),
                conditions::test_of_test(),
            ));
        }
        let span = start.through(self.tree[pattern].span());
        self.ends_test(span, ["x is pattern", "y"])?;
        Ok(self.add(span, ExprKind::Is(value, pattern)))
    }

    /// The arms that a `?`, a call or a member follows.
    fn arms_within(&self, mut value: ExprId) -> Option<ExprId> {
        loop {
            value = match self.tree[value].kind {
                ExprKind::Arms(_) => return Some(value),
                ExprKind::Try(value)
                | ExprKind::Call(value, _)
                | ExprKind::Member(value, _)
                | ExprKind::Method {
                    receiver: value, ..
                } => value,
                _ => return None,
            }
        }
    }

    /// Rejects `is` or a tighter operator after the test at `span`. A test too
    /// long to repeat is shown as the first of `placeholders`.
    fn ends_test(&self, span: Span, placeholders: [&str; 2]) -> Parsed<()> {
        let next = self.current;
        let is_tighter = infix(next.kind).is_some_and(|infix| infix.level > IS);
        if next.kind != Kind::KwIs && !is_tighter {
            return Ok(());
        }
        let operand = self.unexpected().operand_after(self.at);
        let sides = self.short(span).zip(operand).map(<[&str; 2]>::from);
        Err(SyntaxError::late(
            LateCheck::Unordered,
            next.span(),
            conditions::test_needs_parentheses(
                next.text(self.source),
                sides.unwrap_or(placeholders),
            ),
        ))
    }

    fn operand(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Minus => {
                let token = self.bump();
                let value = self.nested(Self::operand)?;
                Ok(self.negated(token, value))
            }
            Kind::Bang => {
                let token = self.bump();
                let value = self.nested(Self::operand)?;
                Ok(self.unary(UnaryOp::Not, token, value))
            }
            Kind::EqEq => self.equal(),
            _ => {
                let value = self.primary()?;
                self.postfix(value)
            }
        }
    }

    fn postfix(&mut self, mut value: ExprId) -> Parsed<ExprId> {
        loop {
            if matches!(self.peek(), Kind::CallParen | Kind::Question | Kind::Dot) {
                self.wrap()?;
            }
            value = match self.peek() {
                Kind::CallParen => {
                    let Spanned {
                        value: arguments,
                        span: end,
                    } = self.arguments()?;
                    let span = self.tree[value].span.through(end);
                    self.add(span, ExprKind::Call(value, arguments))
                }
                Kind::Question => {
                    let question = self.bump();
                    let span = self.tree[value].span.through(question.span());
                    self.add(span, ExprKind::Try(value))
                }
                Kind::Dot => self.member(value)?,
                _ => return Ok(value),
            };
        }
    }

    fn equal(&mut self) -> Parsed<ExprId> {
        let equals = self.bump();
        let name = self.expect(Kind::Ident, "a name to compare with")?;
        Ok(self.add(
            equals.span().through(name.span()),
            ExprKind::Equal(Name(name.span())),
        ))
    }

    /// What follows a `.`: a builder's record, a range's end, or a member.
    fn member(&mut self, value: ExprId) -> Parsed<ExprId> {
        let before = self.tokens[self.at - 1].kind;
        self.bump();
        match self.peek() {
            Kind::LBrace => return self.build(value),
            Kind::Dot => return self.range(before, value),
            _ => {}
        }
        let member = self.any_name()?;
        self.not_an_exponent(before, value, member)?;
        let start = self.tree[value].span;
        if self.peek() != Kind::CallParen {
            return Ok(self.add(
                start.through(member.span()),
                ExprKind::Member(value, name(member)),
            ));
        }
        let Spanned {
            value: arguments,
            span: end,
        } = self.arguments()?;
        Ok(self.add(
            start.through(end),
            ExprKind::Method {
                receiver: value,
                name: name(member),
                arguments,
            },
        ))
    }

    /// `1.e5` reads the member `e5` of `1`, which no numeral has.
    fn not_an_exponent(&self, before: Kind, value: ExprId, member: Token) -> Parsed<()> {
        let digits = member.text(self.source).strip_prefix(['e', 'E']);
        let is_exponent = digits
            .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()));
        let Expr { span, kind } = self.tree[value];
        if !is_exponent
            || before != Kind::Number
            || !matches!(kind, ExprKind::Number(_))
            || span.end + 1 != member.start
        {
            return Ok(());
        }
        let whole = span.text(self.source);
        let exponent = member.text(self.source);
        Err(SyntaxError::late(
            LateCheck::Literal,
            span.through(member.span()),
            literals::decimal_needs_fraction(whole, exponent),
        ))
    }

    /// The record after `.` is checked to be one without a base once the
    /// tree is built.
    fn build(&mut self, function: ExprId) -> Parsed<ExprId> {
        let record = self.record()?;
        let span = self.tree[function].span.through(self.tree[record].span);
        Ok(self.add(span, ExprKind::Build { function, record }))
    }

    /// A range's second `.`, after its start's first: the start is a whole
    /// number, a character or `_`, written alone.
    fn range(&mut self, before: Kind, value: ExprId) -> Parsed<ExprId> {
        let Expr { span, kind } = self.tree[value];
        let start = match (before, kind) {
            (Kind::Wild, ExprKind::Wild) => None,
            (Kind::Number | Kind::Char, ExprKind::Number(numeral)) => Some(Bound {
                numeral,
                negative: false,
            }),
            _ => {
                let first = span.text(self.source);
                let last = self.unexpected().operand_after(self.at);
                return Err(SyntaxError::new(
                    span,
                    expressions::range_of_values(RangeEnd::First { first, last }, false),
                ));
            }
        };
        self.bump();
        self.no_name_as_range_end(span)?;
        let Spanned {
            value: end,
            span: last,
        } = self.range_end()?;
        Ok(self.add(span.through(last), ExprKind::Range { start, end }))
    }

    /// `0..n`, whose first end is at `start`.
    fn no_name_as_range_end(&self, start: Span) -> Parsed<()> {
        if self.peek() != Kind::Ident {
            return Ok(());
        }
        let context = self.unexpected();
        let Some(last) = context.operand_after(self.at - 1) else {
            return Ok(());
        };
        // `0`, two dots and the token, alone between brackets.
        let before = self.at.saturating_sub(4);
        let is_listed = self.tokens[before].kind == Kind::LBracket
            && context.closing_of(before) == context.operand_end(self.at).map(|last| last + 1);
        // A clause's own parameters and a tag's payload can be patterns.
        let is_value = match self.tokens[before].kind {
            Kind::Arrow | Kind::Eq => true,
            Kind::CallParen => {
                before > self.line + 1 && self.tokens[before - 1].kind != Kind::TypeIdent
            }
            _ => false,
        };
        let span = self.current.span();
        let span = if is_listed {
            let close = context.closing_of(before).unwrap_or(before);
            self.tokens[before]
                .span()
                .through(self.tokens[close].span())
        } else {
            span
        };
        let first = start.text(self.source);
        Err(SyntaxError::new(
            span,
            expressions::range_of_values(RangeEnd::Last { first, last }, is_listed || is_value),
        ))
    }

    fn arguments(&mut self) -> Parsed<Spanned<Run<ExprId>>> {
        self.bump();
        let arguments = self
            .exprs(
                Empty::Allowed,
                |kind| matches!(kind, Kind::Bar | Kind::Dot) || can_begin_expr(kind),
                "an expression",
                |parser| match parser.peek() {
                    Kind::Bar => parser.nested(Self::lambda),
                    Kind::Dot => parser.nested(Self::section),
                    _ => parser.expr(),
                },
            )?
            .items;
        let close = self.expect(Kind::RParen, "`)`")?;
        Ok(Spanned::new(arguments, close.span()))
    }

    /// A section, `.trim().len()`, is the lambda `|x| x.trim().len()`.
    ///
    /// The dot names the parameter, since no written name can be a dot.
    fn section(&mut self) -> Parsed<ExprId> {
        let dot = self.current;
        if matches!(self.tokens[self.at + 1].kind, Kind::Number | Kind::Decimal) {
            return Err(SyntaxError::new(
                dot.span().through(self.tokens[self.at + 1].span()),
                expressions::section_by_position(self.tokens[self.at + 1].text(self.source)),
            ));
        }
        let parameter = Name(dot.span());
        let receiver = self.add(dot.span(), ExprKind::Name(parameter));
        self.wrap()?;
        let member = self.member(receiver)?;
        let body = self.postfix(member)?;
        if infix(self.peek()).is_some() || self.peek() == Kind::KwIs {
            let operator = self.current;
            let whole = self.binary_from(body, 0).ok();
            return Err(self.operator_after_section(operator, whole));
        }
        let span = dot.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Section(body)))
    }

    fn operator_after_section(&self, operator: Token, whole: Option<ExprId>) -> SyntaxError {
        let lambda = whole.and_then(|whole| self.section_lambda(whole));
        SyntaxError::new(
            operator.span(),
            expressions::section_with_operator(operator.text(self.source), lambda),
        )
    }

    fn section_lambda(&self, whole: ExprId) -> Option<SectionLambda<'_>> {
        // The text after the chain may read the argument again, as a second
        // section would, or be too long to offer whole.
        let section = self.tree[whole].span.text(self.source);
        if section.contains('\n') || section.len() > 60 {
            return None;
        }
        let used = |name: &&str| {
            section
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| word == *name)
        };
        let parameter = ["x", "it", "value"]
            .into_iter()
            .find(|name| !used(name))
            .unwrap_or("parameter");
        Some(SectionLambda { parameter, section })
    }

    /// Each parameter is an operand, which contains no `or`, or names the
    /// whole of one, `f is Finder(s)`, as a clause's parameter may.
    fn lambda(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let parameters = self
            .exprs(
                Empty::Refused,
                can_begin_expr,
                "a pattern",
                Self::lambda_parameter,
            )?
            .items;
        self.expect(Kind::Bar, "`|`")?;
        let body = self.expr()?;
        let patterns = self.patterns().parameters(Taker::Lambda, parameters)?;
        let span = open.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Lambda(patterns, body)))
    }

    fn lambda_parameter(&mut self) -> Parsed<ExprId> {
        let parameter = self.operand()?;
        if self.peek() == Kind::KwIs {
            return self.is(parameter);
        }
        Ok(parameter)
    }

    fn primary(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Wild => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Wild))
            }
            Kind::Ident | Kind::TypeIdent | Kind::EffectIdent => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Name(name(token))))
            }
            Kind::Number | Kind::Char | Kind::Decimal => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Number(numeral(token))))
            }
            Kind::StrStart => self.string(),
            Kind::KwIf => Err(self.misplaced_if(NestedIf::Operand)),
            Kind::LParen => self.parenthesized(),
            Kind::LBracket => self.list(),
            Kind::LBrace => self.record(),
            _ => {
                self.note("an expression");
                Err(self.fail())
            }
        }
    }

    /// An `if`'s `else` extends as far as an expression goes, so an `if`
    /// begins an expression and is not an operand.
    fn if_(&mut self) -> Parsed<ExprId> {
        let keyword = self.bump();
        let condition = self.condition()?;
        self.if_after(keyword, condition)
    }

    fn if_after(&mut self, keyword: Token, condition: ExprId) -> Parsed<ExprId> {
        self.choice_from(keyword, keyword, condition)
    }

    /// Each further condition is an `if` in the place of the `else` before it.
    fn choice_from(&mut self, first: Token, keyword: Token, condition: ExprId) -> Parsed<ExprId> {
        // A line `if … return …` below an `if` with no `else` reads as that
        // `if`'s next condition, whichever of the two the writer meant.
        if first != keyword && self.peek() == Kind::KwReturn {
            return Err(SyntaxError::new(
                first.span(),
                conditions::if_needs_else_before_return(OnlyBranch::Value, None),
            ));
        }
        let is_body = self
            .token_before(first)
            .is_some_and(|before| before.kind == Kind::Arrow);
        let case = if is_body { Case::Body } else { Case::Value };
        let yes = self.guarded_result(case)?;
        if let Some(next) = self.eat(Kind::KwIf) {
            let next_condition = self.condition()?;
            let no = self.nested(|parser| parser.choice_from(first, next, next_condition))?;
            return Ok(self.choice(keyword, condition, yes, no));
        }
        let next = self.peek();
        if next != Kind::KwElse
            && (next.is_closing() || matches!(next, Kind::Eof | Kind::Comma) || self.breaks_line())
        {
            self.note("`else`");
            let foreign = self.unexpected().known_mistake();
            return Err(foreign.unwrap_or_else(|| self.if_without_else(first, condition, yes)));
        }
        if next == Kind::Eq
            && let Some(error) = self.binding_in_branch(first, condition, yes)
        {
            return Err(error);
        }
        let otherwise = self.expect(Kind::KwElse, "`else`")?;
        let no = self.last_result(otherwise, case)?;
        Ok(self.choice(keyword, condition, yes, no))
    }

    /// `if a then name = b`, whose `=` is the next token.
    fn binding_in_branch(
        &self,
        first: Token,
        condition: ExprId,
        yes: ExprId,
    ) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[yes].kind else {
            return None;
        };
        let value = self.unexpected().value_after(self.at);
        Some(self.name_bound_in_branch(first, condition, name, value.as_deref()))
    }

    fn name_bound_in_branch(
        &self,
        first: Token,
        condition: ExprId,
        name: Name,
        value: Option<&str>,
    ) -> SyntaxError {
        let name = name.text(self.source);
        let written = self
            .short(self.tree[condition].span)
            .zip(value)
            .map(|(condition, value)| format!("{name} = if {condition} then {value} else {name}"))
            .filter(|written| is_short(written));
        SyntaxError::new(
            first.span(),
            conditions::if_binds_name(name, written.as_deref()),
        )
    }

    /// The name that a block of one binding, `(name = value)`, binds.
    fn only_binding(&self, block: ExprId) -> Option<(Name, Span)> {
        let ExprKind::Block(lines) = self.tree[block].kind else {
            return None;
        };
        let [Statement::Binding { pattern, value }] = self.tree[lines] else {
            return None;
        };
        match self.tree[pattern] {
            Pattern::Bind(name) => Some((name, self.tree[value].span)),
            _ => None,
        }
    }

    /// `first` begins the `if`, and `yes` is what its last condition chooses.
    fn if_without_else(&self, first: Token, condition: ExprId, yes: ExprId) -> SyntaxError {
        if let Some((name, value)) = self.only_binding(yes) {
            return self.name_bound_in_branch(first, condition, name, self.short(value));
        }
        let is_bound = self
            .token_before(first)
            .is_some_and(|before| before.kind == Kind::Eq);
        let branch = if !is_bound && self.tree.is_unit_branch(yes, self.source) {
            OnlyBranch::Effect
        } else {
            OnlyBranch::Value
        };
        let written = self.short(first.span().through(self.tree[yes].span));
        let has_line_below =
            self.breaks_line() && !self.peek().is_closing() && self.peek() != Kind::Eof;
        if branch == OnlyBranch::Value && first.begins_line(self.source) && has_line_below {
            let early = self
                .short(self.tree[condition].span)
                .zip(self.short(self.tree[yes].span))
                .map(|(condition, value)| format!("if {condition} return {value}"));
            return SyntaxError::new(
                first.span(),
                conditions::if_needs_else_or_return(written, early.as_deref()),
            );
        }
        SyntaxError::new(first.span(), conditions::if_needs_else(branch, written))
    }

    fn token_before(&self, token: Token) -> Option<Token> {
        let at = self
            .tokens
            .partition_point(|other| other.start < token.start);
        Some(self.tokens[at.checked_sub(1)?])
    }

    fn choice(&mut self, keyword: Token, condition: ExprId, yes: ExprId, no: ExprId) -> ExprId {
        let span = keyword.span().through(self.tree[no].span);
        self.add(span, ExprKind::If { condition, yes, no })
    }

    fn range_end(&mut self) -> Parsed<Spanned<Option<Bound>>> {
        if let Some(wild) = self.eat(Kind::Wild) {
            return Ok(Spanned::new(None, wild.span()));
        }
        let minus = self.eat(Kind::Minus);
        match self.peek() {
            Kind::Number | Kind::Char => {
                let end = self.bump();
                let span =
                    minus.map_or_else(|| end.span(), |minus| minus.span().through(end.span()));
                Ok(Spanned::new(
                    Some(Bound {
                        numeral: numeral(end),
                        negative: minus.is_some(),
                    }),
                    span,
                ))
            }
            _ => {
                if minus.is_none() {
                    self.note("`_`");
                }
                self.note("the range's last number");
                Err(self.fail())
            }
        }
    }

    fn parenthesized(&mut self) -> Parsed<ExprId> {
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
            // `->` is here so that the arm can say it needs `then`. Only
            // `is` takes arms with guards: elsewhere an `if` begins a line.
            Kind::KwThen | Kind::KwReturn | Kind::Arrow => {
                self.not_a_bare_return()?;
                let first = value_of(&self.tree, first, blocks::line_in_pattern)?;
                self.arms(open, first)
            }
            Kind::KwIf if is_match => {
                let first = value_of(&self.tree, first, blocks::line_in_pattern)?;
                self.arms(open, first)
            }
            _ if self.next_line() => self.lines_from(open, first),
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

    /// A line beginning `return` goes on with the one before.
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

    fn arms(&mut self, open: Token, first: ExprId) -> Parsed<ExprId> {
        let mark = self.stacks.arms.len();
        let arm = self.arm(first)?;
        self.stacks.arms.push(arm);
        while self.next_line() {
            if self.peek() == Kind::KwIf {
                return Err(self.here(conditions::arm_needs_pattern()));
            }
            if self.peek() == Kind::KwElse {
                let result = self.unexpected().value_after(self.at);
                return Err(self.here(conditions::else_as_arm(result.as_deref())));
            }
            let pattern = self.expr()?;
            let arm = self.arm(pattern)?;
            self.stacks.arms.push(arm);
        }
        self.note("a new line");
        let close = self.expect(Kind::RParen, "`)`")?;
        let arms = finish(&mut self.tree, &mut self.stacks.arms, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::Arms(arms)))
    }

    fn arm(&mut self, written: ExprId) -> Parsed<Arm> {
        let results = match self.peek() {
            Kind::KwIf => self.guards(Case::Arm)?,
            Kind::KwReturn => Results::unguarded(self.return_expr()?),
            Kind::Arrow => return Err(self.unexpected().arm_without_then()),
            Kind::KwThen if self.tokens[self.at + 1].kind == Kind::KwIf => {
                self.bump();
                return Err(self.misplaced_if(NestedIf::AfterArmThen));
            }
            _ => {
                self.note("`if`");
                Results::unguarded(self.guarded_result(Case::Arm)?)
            }
        };
        let pattern = self.patterns().pattern(written)?;
        Ok(Arm { pattern, results })
    }

    fn tuple(&mut self, open: Token, first: ExprId) -> Parsed<ExprId> {
        let mark = self.stacks.exprs.len();
        self.stacks.exprs.push(first);
        while self.eat(Kind::Comma).is_some() {
            if !can_begin_expr(self.peek()) {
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

    /// A name or a member alone does nothing on a line before the last. With a
    /// line after it on its row it is most likely another language's keyword or
    /// call, `let x = 1`, so it is reported here, whatever else fails in the
    /// file.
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

    fn lines_from(&mut self, open: Token, first: Written) -> Parsed<ExprId> {
        let mark = self.stacks.statements.len();
        self.stacks.statements.push(first);
        while self.next_line() {
            self.no_name_before_line()?;
            let last = *self.stacks.statements.last().expect("a block has a line");
            self.not_a_definition(open, last)?;
            let start = self.at;
            let statement = self.statement()?;
            if !matches!(statement, Written::Value(_)) {
                self.mark_meant(start);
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

    /// Only a file or a type contains definitions, so one read as a block's
    /// line is reported as itself.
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

    fn string(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let mark = self.stacks.parts.len();
        loop {
            match self.peek() {
                Kind::StrText => {
                    let text = self.bump().span();
                    self.stacks.parts.push(StringPart::Text(text));
                }
                Kind::InterpolationStart => {
                    self.bump();
                    let value = self.expr()?;
                    self.stacks.parts.push(StringPart::Interpolation(value));
                    if self.peek() == Kind::Colon {
                        return Err(self.interpolation_width(value));
                    }
                    self.expect(Kind::InterpolationEnd, "`}`")?;
                }
                _ => break,
            }
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        let parts = finish(&mut self.tree, &mut self.stacks.parts, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::String(parts)))
    }

    /// `${value:<12}` was `"${value}".pad_end(12)`, and `${value:>7}` was
    /// `"${value}".pad_start(7)`.
    fn interpolation_width(&self, value: ExprId) -> SyntaxError {
        let [align, width] =
            [1, 2].map(|ahead| self.tokens[(self.at + ahead).min(self.tokens.len() - 1)]);
        let method = match align.kind {
            Kind::Lt => Some("pad_end"),
            Kind::Gt => Some("pad_start"),
            _ => None,
        };
        let padding = method.map(|method| Padding {
            value: self.tree[value].span.text(self.source),
            method,
            width: (width.kind == Kind::Number).then(|| width.text(self.source)),
        });
        self.here(literals::interpolation_with_width(padding))
    }

    fn list(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let Listed {
            items: elements,
            trailing,
        } = self.exprs(Empty::Allowed, can_begin_expr, "an expression", Self::expr)?;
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

    fn record(&mut self) -> Parsed<ExprId> {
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

    /// A name alone is its own value.
    ///
    /// A path such as `a.b` names a field of a field, which only an update
    /// replaces, and `_: value` is a field only a builder's record keeps.
    fn field(&mut self) -> Parsed<()> {
        let field = self.bump();
        let names = self.stacks.names.len();
        if field.kind == Kind::Wild {
            self.stacks.names.push(name(field));
            let path = finish(&mut self.tree, &mut self.stacks.names, names);
            if self.eat(Kind::Colon).is_none() {
                self.note("`:`");
                let mut error = self.fail();
                expressions::help_with_wild_field(&mut error.message);
                return Err(error);
            }
            let value = self.expr()?;
            self.stacks.fields.push(Field { path, value });
            return Ok(());
        }
        self.stacks.names.push(name(field));
        while self.eat(Kind::Dot).is_some() {
            let next = name(self.expect(Kind::Ident, "a field's name")?);
            self.stacks.names.push(next);
        }
        let path = finish(&mut self.tree, &mut self.stacks.names, names);
        let value = match self.eat(Kind::Colon) {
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
        self.stacks.fields.push(Field { path, value });
        Ok(())
    }

    /// A `*` alone is a pattern's rest that the pattern does not name.
    fn rest(&mut self) -> Parsed<Option<ExprId>> {
        self.note("`*`");
        let Some(star) = self.eat(Kind::Star) else {
            return Ok(None);
        };
        let rest = if can_begin_expr(self.peek()) {
            self.expr()?
        } else {
            self.atom(star, ExprKind::Wild)
        };
        Ok(Some(rest))
    }

    /// `*front, a, b` is a list that ends in `a` and `b`, which may copy
    /// more lists, `*front, a, *back`.
    fn ending(&mut self, front: ExprId) -> Parsed<ExprId> {
        let last = self
            .exprs(
                Empty::Allowed,
                |kind| kind == Kind::Star || can_begin_expr(kind),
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

    fn named_type(&mut self, token: Token, arguments: Run<TypeId>, end: Span) -> TypeId {
        self.tree.add_type(Type::Named {
            span: token.span().through(end),
            name: name(token),
            arguments,
        })
    }

    fn add(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.tree.add(Expr { span, kind })
    }

    fn atom(&mut self, token: Token, kind: ExprKind) -> ExprId {
        self.add(token.span(), kind)
    }

    /// A `-` before a range's first end, as in `-3..5`, is that end's sign.
    fn negated(&mut self, token: Token, value: ExprId) -> ExprId {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Range {
                start: Some(start),
                end,
            } if !start.negative => self.add(
                token.span().through(span),
                ExprKind::Range {
                    start: Some(Bound {
                        negative: true,
                        ..start
                    }),
                    end,
                },
            ),
            _ => self.unary(UnaryOp::Negate, token, value),
        }
    }

    fn unary(&mut self, op: UnaryOp, token: Token, value: ExprId) -> ExprId {
        let span = token.span().through(self.tree[value].span);
        self.add(span, ExprKind::Unary(op, value))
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Enclosing {
    File,
    MethodBlock,
}

#[derive(Debug)]
struct ReadRow<T> {
    members: Vec<T>,
    open: bool,
    span: Span,
}

#[derive(Clone, Copy, Debug)]
struct Unordered {
    op: BinaryOp,
    left: ExprId,
    right: ExprId,
}

fn finish<T: Pooled>(tree: &mut Tree, stack: &mut Vec<T>, mark: usize) -> Run<T> {
    let run = tree.run(&stack[mark..]);
    stack.truncate(mark);
    run
}

/// Parenthesized types are a function type's parameters when an arrow
/// follows them.
#[derive(Clone, Copy)]
enum Operand {
    Listed {
        members: Run<TypeId>,
        span: Span,
        trailing: bool,
    },
    One(TypeId),
}

/// A binding and an early-return line may appear only as a block's lines.
fn value_of(
    tree: &Tree,
    line: Written,
    refused: fn(blocks::BlockLine) -> Message,
) -> Parsed<ExprId> {
    let found = match line {
        Written::Value(value) => return Ok(value),
        Written::Binding { .. } => blocks::BlockLine::Binding,
        Written::Else { .. } | Written::If { .. } => blocks::BlockLine::EarlyReturn,
    };
    Err(SyntaxError::late(
        LateCheck::LineAsMember,
        line.span(tree),
        refused(found),
    ))
}

const fn begins_item(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Ident
            | Kind::EffectIdent
            | Kind::TypeIdent
            | Kind::KwPackage
            | Kind::KwImport
            | Kind::KwExport
            | Kind::KwExpect
            | Kind::LParen
    )
}

fn one_tuple(span: Span, member: Option<&str>) -> SyntaxError {
    let alone = member.map(|member| format!("({member})"));
    SyntaxError::late(
        LateCheck::OneMemberTuple,
        span,
        expressions::tuple_of_one(alone.as_deref()),
    )
}

/// `max_size` for `MAX_SIZE` and for `MaxSize`.
pub(crate) fn snake_case(name: &str) -> String {
    let mut written = String::with_capacity(name.len() + 2);
    let mut follows_lowercase = false;
    for character in name.chars() {
        if character.is_ascii_uppercase() && follows_lowercase {
            written.push('_');
        }
        follows_lowercase = character.is_ascii_lowercase();
        written.push(character.to_ascii_lowercase());
    }
    written
}

fn uncapitalised(name: &str) -> String {
    let mut characters = name.chars();
    characters.next().map_or_else(String::new, |first| {
        format!("{}{}", first.to_ascii_lowercase(), characters.as_str())
    })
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

/// A comparison orders the operators on either side of it.
fn nearest_unordered(tree: &Tree, expression: ExprId, op: BinaryOp) -> Option<Unordered> {
    // A parenthesized expression is a group, which orders what it contains.
    let ExprKind::Binary {
        op: before,
        left,
        right,
    } = tree[expression].kind
    else {
        return None;
    };
    if !combines_values(before) {
        return None;
    }
    nearest_unordered(tree, right, op).or_else(|| {
        is_unordered(before, op).then_some(Unordered {
            op: before,
            left,
            right,
        })
    })
}

/// A shift binds tighter than `&`, `|` and `^`, so a shift on their right
/// is parsed whole with its operands.
///
/// A shift inside a comparison is ordered by the comparison.
fn leading_unordered(tree: &Tree, op: BinaryOp, expression: ExprId) -> Option<Unordered> {
    let ExprKind::Binary {
        op: after,
        left,
        right,
    } = tree[expression].kind
    else {
        return None;
    };
    is_unordered(op, after).then_some(Unordered {
        op: after,
        left,
        right,
    })
}

const fn combines_values(op: BinaryOp) -> bool {
    !matches!(
        op,
        BinaryOp::Equal
            | BinaryOp::NotEqual
            | BinaryOp::Less
            | BinaryOp::LessEqual
            | BinaryOp::Greater
            | BinaryOp::GreaterEqual
    )
}

const fn is_ordering(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Less | BinaryOp::LessEqual | BinaryOp::Greater | BinaryOp::GreaterEqual
    )
}

const fn is_bitwise(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Xor)
}

const fn is_shift(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight)
}

/// `^` beside `&` or `|` needs parentheses.
///
/// So does a shift beside arithmetic, `&`, `|`, `^` or another shift.
const fn is_unordered(before: BinaryOp, after: BinaryOp) -> bool {
    if is_bitwise(before) && is_bitwise(after) {
        return matches!(before, BinaryOp::Xor) != matches!(after, BinaryOp::Xor);
    }
    (is_shift(before) || is_shift(after)) && combines_values(before) && combines_values(after)
}

const fn spelled(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Or => "|",
        BinaryOp::Xor => "^",
        BinaryOp::And => "&",
        BinaryOp::Equal => "==",
        BinaryOp::NotEqual => "!=",
        BinaryOp::Less => "<",
        BinaryOp::LessEqual => "<=",
        BinaryOp::Greater => ">",
        BinaryOp::GreaterEqual => ">=",
        BinaryOp::ShiftLeft => "<<",
        BinaryOp::ShiftRight => ">>",
        BinaryOp::Add => "+",
        BinaryOp::Subtract => "-",
        BinaryOp::Multiply => "*",
        BinaryOp::Divide => "/",
        BinaryOp::Remainder => "%",
    }
}
