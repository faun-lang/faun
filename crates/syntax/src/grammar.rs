//! The grammar of `grammar.ebnf`, read by recursive descent.
//!
//! A file is lines, each one item. A line begins with a keyword, a type's
//! name, or an expression, and the token after that expression says what the
//! line is; [`lines`](super::lines) makes the heads that are patterns into
//! patterns. A body of several lines is a block, `(` … `)`, read as an
//! expression, so a line is whole when it is read. Every choice is made by the
//! next token. Each rule of the file is a method here, and the `ebnf` tests
//! check that the file is LL(1) and that this reads what it does.
//!
//! A line that cannot be read is an error, and reading goes on from the next
//! line, so one file's errors are all found at once.

use super::ast::Item;
use super::ast::{
    Align, Arm, BinaryOp, Bound, Constraint, ConstructorDecl, Dependency, Export, ExportsDecl,
    Exposure, Expr, ExprId, ExprKind, Field, HeaderDecl, HeaderField, HeaderKind, HeaderValue,
    ImportDecl, Name, Numeral, NumeralKind, Pooled, Run, Span, StringPart, Tree, Type, TypeField,
    TypeId, UnaryOp, Width,
};
use super::error::{Advised, SyntaxError};
use super::lex::{Kind, Token};
use super::lines::{self, Grouping, Line, MethodBlock, Read, Typed, WhereList, Written};

type Parsed<T> = Result<T, SyntaxError>;

/// How many syntax errors a file is read for: the rest of it is passed over
/// once there are this many.
pub(crate) const ERRORS_SHOWN: usize = 20;

pub(crate) fn file(tokens: &[Token], source: &str) -> File {
    let mut parser = Parser {
        tokens,
        source,
        at: 0,
        current: tokens[0],
        expected: Vec::new(),
        errors: Vec::new(),
        tree: Tree::default(),
        stacks: Stacks::default(),
    };
    // Each line is made an item as it is read: no file's worth of lines
    // is kept. A line that cannot be read, or makes no item, is an error
    // item where it is written.
    let mut grouping = Grouping::new(source, None);
    parser.lines(Enclosing::File, |parser, line, span| {
        grouping.add_line(&mut parser.tree, line, span);
    });
    let (items, first_error) = grouping.finish();
    File {
        items,
        first_error,
        tree: parser.tree,
        errors: parser.errors,
    }
}

/// What a file's tokens are read as: its items, the first line read that
/// made none, the expressions and patterns they hold, and the error of
/// each line that could not be read, which, where there are any, are what
/// is said.
pub(crate) struct File {
    pub(crate) items: Vec<Item>,
    pub(crate) first_error: Option<SyntaxError>,
    pub(crate) tree: Tree,
    pub(crate) errors: Vec<SyntaxError>,
}

struct Parser<'a> {
    tokens: &'a [Token],
    source: &'a str,
    at: usize,
    /// The token at `at`, kept apart so that looking at it is one load.
    current: Token,
    /// What was looked for at the current token, for the message if none
    /// of it is there.
    expected: Vec<&'static str>,
    errors: Vec<SyntaxError>,
    /// The expressions and patterns read so far.
    tree: Tree,
    stacks: Stacks,
}

/// The binding strength of an infix operator, loosest first, and what it
/// makes. `^` stands at `|`'s level and takes no more than `&` would on
/// its right, and is refused beside either unparenthesized: it has no
/// order with them. A shift binds tighter than a comparison and takes one
/// operand on its right, and is refused beside arithmetic, `&`, `|`, `^`
/// or another shift unparenthesized: it has no order with them.
const fn infix(kind: Kind) -> Option<(u8, BinaryOp)> {
    Some(match kind {
        Kind::Bar => (OR, BinaryOp::Or),
        Kind::Caret => (OR, BinaryOp::Xor),
        Kind::Amp => (AND, BinaryOp::And),
        Kind::EqEq => (5, BinaryOp::Equal),
        Kind::Ne => (5, BinaryOp::NotEqual),
        Kind::Lt => (5, BinaryOp::Less),
        Kind::Le => (5, BinaryOp::LessEqual),
        Kind::Gt => (5, BinaryOp::Greater),
        Kind::Ge => (5, BinaryOp::GreaterEqual),
        Kind::Shl => (SHIFT, BinaryOp::ShiftLeft),
        Kind::Shr => (SHIFT, BinaryOp::ShiftRight),
        Kind::Plus => (7, BinaryOp::Add),
        Kind::Minus => (7, BinaryOp::Subtract),
        Kind::Slash => (8, BinaryOp::Divide),
        Kind::Percent => (8, BinaryOp::Remainder),
        Kind::Star => (8, BinaryOp::Multiply),
        _ => return None,
    })
}

/// How tightly `|` binds, and `^` on its left: looser than everything else.
const OR: u8 = 1;

/// How tightly `&` binds, and `^` on its right: tighter than `|`.
const AND: u8 = 3;

/// How tightly a shift binds on its left: tighter than a comparison. It
/// stands below arithmetic only so that arithmetic on its left meets it in
/// one loop, where the two are refused together.
const SHIFT: u8 = 6;

/// How tightly `is` binds: looser than a comparison, tighter than `&`.
const IS: u8 = 4;

/// Whether an expression can begin with `kind`.
const fn can_begin_expr(kind: Kind) -> bool {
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

/// Whether a type can begin with `kind`.
/// A row a type writes, tags or fields, and how its `*` is told.
struct Row {
    /// What the row is called.
    what: &'static str,
    /// What it holds besides its `*`.
    contents: &'static str,
    /// What begins a member, and what is looked for there.
    begins: fn(Kind) -> bool,
    member: &'static str,
    /// Whether a member is a name and its `:`.
    named: bool,
    brackets: [&'static str; 2],
    close: Kind,
    closing: &'static str,
}

const TAGS: Row = Row {
    what: "tag row",
    contents: "tags",
    begins: |kind| kind == Kind::TypeIdent,
    member: "a type name",
    named: false,
    brackets: ["[", "]"],
    close: Kind::RBracket,
    closing: "`]`",
};

const FIELDS: Row = Row {
    what: "record type",
    contents: "fields",
    begins: |kind| kind == Kind::Ident,
    member: "a name",
    named: true,
    brackets: ["{", "}"],
    close: Kind::RBrace,
    closing: "`}`",
};

const fn can_begin_type(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::TypeIdent | Kind::Ident | Kind::Wild | Kind::LParen | Kind::LBracket | Kind::LBrace
    )
}

/// Whether `kind` is a name of any sort.
const fn is_name(kind: Kind) -> bool {
    matches!(kind, Kind::Ident | Kind::EffectIdent | Kind::TypeIdent)
}

impl Parser<'_> {
    const fn peek(&self) -> Kind {
        self.current.kind
    }

    /// Go to the token at `at`.
    fn seek(&mut self, at: usize) {
        self.at = at;
        self.current = self.tokens[at];
    }

    /// Take the current token, which the end of the file never gives up.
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

    /// Take a `kind`, said as `what` where it is missing.
    fn expect(&mut self, kind: Kind, what: &'static str) -> Parsed<Token> {
        self.eat(kind).ok_or_else(|| {
            self.note(what);
            self.fail()
        })
    }

    /// Note that a type was looked for at the current token.
    fn note_type_starts(&mut self) {
        for what in ["a type name", "a name", "`_`", "`(`", "`[`", "`{`"] {
            self.note(what);
        }
    }

    /// Note that `what` was looked for at the current token.
    fn note(&mut self, what: &'static str) {
        if !self.expected.contains(&what) {
            self.expected.push(what);
        }
    }

    /// `xs = x [ "," [ xs ] ]`, or nothing where it may be `empty`: an
    /// `item` wherever one `begins`, commas between, and perhaps one after,
    /// which is said with the items.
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

    /// [`Self::listed`], each item kept in a vector.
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

    /// [`Self::listed`], of expressions held in the tree as one run.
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

    /// Why the current token cannot be read: what was looked for, or what
    /// is wrong with the token itself.
    fn fail(&self) -> SyntaxError {
        let token = self.current;
        let text = token.text(self.source);
        if token.kind == Kind::Apart && text == "==" && self.is_first_on_line(token) {
            return SyntaxError::new(
                token.span(),
                "`==name` compares a part of a pattern, so no line begins with one",
            )
            .help("compare the whole value with a guard: `n if n == limit then …`");
        }
        if let Some(misplaced) = self.misplaced_section(token) {
            return misplaced;
        }
        let message = match token.kind {
            Kind::Error if token.start == token.end => "unterminated string literal".to_owned(),
            Kind::Error => format!("invalid token `{text}`"),
            Kind::MissingExponentDigits => {
                return SyntaxError::new(token.span(), "a decimal exponent needs digits")
                    .help("write digits after the exponent marker and any sign, as in `1.0e+2`");
            }
            Kind::Detached if matches!(text, "." | "..") => {
                format!("`{text}` goes against what it joins: no space around it")
            }
            Kind::Detached => format!("`{text}` goes against what it follows: no space before it"),
            Kind::Apart => apart(text).to_owned(),
            kind => self.unexpected(kind, text),
        };
        SyntaxError::new(token.span(), message)
    }

    /// A dot spaced before and touching a name after, with no operand
    /// before it to read from: a section where none may stand, alone or a
    /// second in one argument. `x .y` is a member spaced, told otherwise.
    fn misplaced_section(&self, token: Token) -> Option<SyntaxError> {
        let text = token.text(self.source);
        let next = self.tokens.get(self.at + 1);
        let operand_before = self
            .at
            .checked_sub(1)
            .is_some_and(|before| self.tokens[before].kind.can_end_line());
        if token.kind == Kind::Detached
            && text == "."
            && !operand_before
            && let Some(next) = next.filter(|next| next.start == token.end && is_name(next.kind))
        {
            let called = self
                .tokens
                .get(self.at + 2)
                .is_some_and(|after| after.kind == Kind::CallParen);
            let member = next.text(self.source);
            let read = if called {
                format!("{member}(…)")
            } else {
                member.to_owned()
            };
            return Some(
                SyntaxError::new(
                    token.span().through(next.span()),
                    format!(
                        "a section, `.{member}`, begins a call's argument and stands nowhere else"
                    ),
                )
                .help(format!(
                    "where the value stands alone or is used again, write a lambda: `|x| x.{read}`"
                )),
            );
        }
        None
    }

    /// What was looked for where `kind`, spelled `text`, stands instead, or
    /// what to write where it is a lambda or a rest out of place.
    fn unexpected(&self, kind: Kind, text: &str) -> String {
        let mut expected = self.expected.clone();
        expected.sort_unstable();
        let expectation = match expected.as_slice() {
            [] => "something else".to_owned(),
            [one] => (*one).to_owned(),
            many => format!("one of {}", many.join(", ")),
        };
        let before = |back: usize| self.at.checked_sub(back).map(|at| self.tokens[at].kind);
        match kind {
            Kind::Bar if expected.contains(&"an expression") => match (before(2), before(1)) {
                (Some(Kind::CallParen | Kind::Comma), Some(Kind::Bar)) => {
                    "a lambda takes one parameter or more: `|_| 3`".to_owned()
                }
                (_, Some(Kind::Bar)) => format!("expected {expectation}, found `{text}`"),
                _ => "a lambda stands only as a call's argument, as functions are passed and not kept: `xs.map(|x| x + 1)`".to_owned(),
            },
            Kind::Star if self.is_second_rest() => {
                "a list holds one rest; to join lists, `front.concat(back)`".to_owned()
            }
            Kind::Eof => format!("expected {expectation} before the end of the file"),
            Kind::Newline => format!("expected {expectation} before the end of the line"),
            _ => format!("expected {expectation}, found `{text}`"),
        }
    }

    /// Whether the current token is a second rest in the list it stands in.
    fn is_second_rest(&self) -> bool {
        let mut depth = 0_u32;
        for token in self.tokens[..self.at].iter().rev() {
            match token.kind {
                Kind::RBracket | Kind::RParen | Kind::RBrace => depth += 1,
                Kind::LBracket if depth == 0 => return false,
                Kind::LBracket | Kind::LParen | Kind::CallParen | Kind::LBrace | Kind::DotParen => {
                    match depth.checked_sub(1) {
                        Some(outer) => depth = outer,
                        None => return false,
                    }
                }
                Kind::Star if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    /// Whether only space stands between the line's start and `token`.
    fn is_first_on_line(&self, token: Token) -> bool {
        let start = usize::try_from(token.start).expect("spans fit in usize");
        self.source[..start]
            .chars()
            .rev()
            .take_while(|&c| c != '\n')
            .all(|c| c == ' ' || c == '\t')
    }

    /// Lines up to the end of the file, or of a method block, each read or
    /// its error kept and the rest of it passed over.
    /// Each line is handed to `each` with where it is written, or `None`
    /// where it could not be read.
    fn lines(&mut self, enclosing: Enclosing, mut each: impl FnMut(&mut Self, Option<Line>, Span)) {
        loop {
            match self.peek() {
                Kind::Eof => return,
                Kind::RParen if enclosing == Enclosing::MethodBlock => return,
                Kind::Newline => {
                    self.bump();
                    continue;
                }
                _ => {}
            }
            let start = self.at;
            let marks = self.stacks.marks();
            match self
                .line()
                .and_then(|line| self.line_end(enclosing).map(|()| line))
            {
                Ok(line) => {
                    let span = self.written_since(start);
                    each(self, Some(line), span);
                }
                Err(error) => {
                    self.errors.push(error);
                    // Past so many, what is read is no longer what was
                    // meant, and each error costs as much as the text
                    // before it: the rest goes unread.
                    if self.errors.len() >= ERRORS_SHOWN {
                        self.seek(self.tokens.len() - 1);
                        let span = self.written_since(start);
                        each(self, None, span);
                        return;
                    }
                    // The whole line is passed over, from its start, so
                    // the rest of a block the error is in is passed too.
                    self.seek(start);
                    self.stacks.truncate(marks);
                    self.pass_line(enclosing);
                    let span = self.written_since(start);
                    each(self, None, span);
                }
            }
        }
    }

    /// Where the tokens from the `start`th to the one before the current
    /// one are written.
    fn written_since(&self, start: usize) -> Span {
        let first = self.tokens[start].span();
        self.at
            .checked_sub(1)
            .filter(|&last| last >= start)
            .map_or(first, |last| first.through(self.tokens[last].span()))
    }

    fn line_end(&mut self, enclosing: Enclosing) -> Parsed<()> {
        match self.peek() {
            Kind::Newline | Kind::Eof => Ok(()),
            Kind::RParen if enclosing == Enclosing::MethodBlock => Ok(()),
            _ => {
                self.note("a new line");
                self.note(match enclosing {
                    Enclosing::MethodBlock => "`)`",
                    Enclosing::File => "the end of the file",
                });
                Err(self.fail())
            }
        }
    }

    /// Pass over what is left of a line that could not be read, up to its
    /// newline, the end of the file, or the method block it is in.
    fn pass_line(&mut self, enclosing: Enclosing) {
        let mut depth = 0_usize;
        loop {
            match self.peek() {
                Kind::Eof => return,
                Kind::Newline if depth == 0 => return,
                Kind::RParen if depth == 0 && enclosing == Enclosing::MethodBlock => return,
                Kind::LParen | Kind::CallParen | Kind::LBracket | Kind::LBrace | Kind::DotParen => {
                    depth += 1;
                }
                Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.bump();
        }
    }

    /// `line`: a keyword's line, a type's, or an expression and what
    /// follows it.
    fn line(&mut self) -> Parsed<Line> {
        match self.peek() {
            Kind::KwPackage => self.package().map(Line::Header),
            Kind::KwImport => self.import().map(Line::Import),
            Kind::KwExport => self.exports().map(Line::Exports),
            Kind::KwExpect => {
                let keyword = self.bump();
                let value = self.expr()?;
                self.no_binding_after()?;
                Ok(Line::Expect(keyword.span(), value))
            }
            Kind::TypeIdent => self.type_line(),
            Kind::Ident | Kind::EffectIdent => self.definition(),
            _ => Err(self.no_head()),
        }
    }

    /// A line defining a name: its signature, a clause, or a value.
    fn definition(&mut self) -> Parsed<Line> {
        let head = self.head()?;
        match self.peek() {
            Kind::Colon => {
                self.bump();
                Ok(Line::Typed(head, self.typed()?))
            }
            Kind::KwIf | Kind::Arrow => self.clause(head),
            Kind::Eq => {
                self.bump();
                let value = self.expr()?;
                self.no_binding_after()?;
                Ok(Line::Value { head, value })
            }
            Kind::Newline | Kind::Eof | Kind::RParen => Err(SyntaxError::new(
                self.tree[head].span,
                "this line belongs to no definition: a body of several lines is \
                 `-> (` … `)`",
            )),
            // `a.add : …` on a line of its own: a constraint after
            // one its line did not end with a comma.
            Kind::Dot if matches!(self.tree[head].kind, ExprKind::Name(_)) => {
                Err(SyntaxError::new(
                    self.tree[head]
                        .span
                        .through(self.tokens[self.at + 1].span()),
                    "a `where` list's constraints are parted by commas, \
                 `where a.zero : a, a.add : (a, a) -> a`, and a list of one to a line \
                 ends each but the last with its comma",
                ))
            }
            _ => {
                self.note("`->`");
                self.note("`:`");
                self.note("`=`");
                Err(self.fail())
            }
        }
    }

    /// A definition's name, or a type's, and the arguments after it: a
    /// clause's patterns, or a type's parameters.
    fn head(&mut self) -> Parsed<ExprId> {
        let token = self.bump();
        let head = self.atom(token, ExprKind::Name(name(token)));
        if self.peek() != Kind::CallParen {
            return Ok(head);
        }
        let (arguments, end) = self.arguments()?;
        Ok(self.add(token.span().through(end), ExprKind::Call(head, arguments)))
    }

    /// Why no line begins with the current token: each begins with a
    /// keyword, a type's name, or the name of what it defines.
    fn no_head(&self) -> SyntaxError {
        let token = self.current;
        if !can_begin_expr(token.kind) {
            return self.fail();
        }
        SyntaxError::new(
            token.span(),
            "a line begins with the name it defines: `name : type`, `name(patterns) -> body` \
             or `name = value`",
        )
    }

    /// A line beginning with a type's name, perhaps with its parameters:
    /// an alias, a constraint alias, or a data declaration.
    fn type_line(&mut self) -> Parsed<Line> {
        let head = self.head()?;
        match self.peek() {
            Kind::Eq => {
                self.bump();
                if self.peek() == Kind::KwWhere {
                    Ok(Line::Constraints(head, self.constraints()?))
                } else {
                    Ok(Line::Alias(head, self.ty()?))
                }
            }
            Kind::Colon => {
                self.bump();
                Ok(Line::Typed(head, self.typed()?))
            }
            Kind::Arrow | Kind::KwIf => Err(SyntaxError::new(
                self.tree[head].span,
                "a clause begins with its name and its patterns: `name(patterns) -> ...`",
            )),
            _ => {
                self.note("`=`");
                self.note("`:`");
                Err(self.fail())
            }
        }
    }

    /// `clause`: `if guard -> body`, after its head.
    fn clause(&mut self, head: ExprId) -> Parsed<Line> {
        let guard = match self.eat(Kind::KwIf) {
            Some(_) => Some(self.expr()?),
            None => None,
        };
        self.expect(Kind::Arrow, "`->`")?;
        let body = self.expr()?;
        self.no_binding_after()?;
        Ok(Line::Clause { head, guard, body })
    }

    /// A clause's or an `expect`'s body read as one expression, which a
    /// binding cannot follow: one written after `->` wants a block.
    fn no_binding_after(&self) -> Parsed<()> {
        if self.peek() == Kind::Eq {
            return Err(SyntaxError::new(
                self.current.span(),
                "a binding belongs to a block: a body of several lines is `-> (` … `)`",
            ));
        }
        Ok(())
    }

    /// A block's line: a value, a binding or a leaving line. Where it
    /// begins `if`, the token after the condition says whether it is the
    /// ternary or a line leaving where its condition holds.
    fn statement(&mut self) -> Parsed<Written> {
        self.no_expect_in_a_block()?;
        self.no_loop()?;
        if self.peek() != Kind::KwIf {
            let value = self.expr()?;
            return self.statement_after(value);
        }
        let keyword = self.bump();
        let condition = self.expr()?;
        if self.peek() != Kind::KwReturn {
            self.note("`return`");
            let ternary = self.if_after(keyword, condition)?;
            self.after_ternary()?;
            return Ok(Written::Value(ternary));
        }
        let early_return = self.return_expr()?;
        Ok(Written::If {
            span: keyword.span().through(self.tree[early_return].span),
            condition,
            early_return,
        })
    }

    /// What a leaving line leaves by: `return value`, its value any
    /// expression, a block among them.
    fn return_expr(&mut self) -> Parsed<ExprId> {
        let keyword = self.expect(Kind::KwReturn, "`return`")?;
        let value = self.expr()?;
        let span = keyword.span().through(self.tree[value].span);
        Ok(self.add(span, ExprKind::Return(value)))
    }

    /// A block's line beginning as a loop would, `for x in` or `while c`:
    /// Faun walks by recursion and folds, and has no loops to read it as.
    fn no_loop(&self) -> Parsed<()> {
        let token = self.current;
        let word = token.span().text(self.source);
        let next = self.tokens.get(self.at + 1).map(|token| token.kind);
        let looping = token.kind == Kind::Ident
            && matches!(word, "for" | "while")
            && matches!(
                next,
                Some(Kind::Ident | Kind::TypeIdent | Kind::Wild | Kind::Number | Kind::LParen)
            );
        if !looping {
            return Ok(());
        }
        Err(
            SyntaxError::new(token.span(), format!("Faun has no `{word}` loop"))
                .label("a loop")
                .help(
                    "walk a list with a function calling itself on the rest, a fold, or a list's \
                 own methods: `fold`, `fold_until`, `map`, `find`",
                ),
        )
    }

    /// A block's line beginning `expect`, which a later assumption will be.
    fn no_expect_in_a_block(&self) -> Parsed<()> {
        if self.peek() != Kind::KwExpect {
            return Ok(());
        }
        Err(SyntaxError::new(
            self.current.span(),
            "`expect` stands only at the top level, as a test",
        )
        .help("to leave where a condition fails, write `condition else return value`"))
    }

    /// Refuse a line's `=` or `else` after a ternary that begins the line:
    /// nothing is bound to one, and an `else` after its own would read as
    /// its.
    fn after_ternary(&self) -> Parsed<()> {
        let message = match self.peek() {
            Kind::Eq => "a ternary is no pattern: nothing is bound to one",
            Kind::KwElse => "a line beginning with a ternary takes no `else` of its own",
            _ => return Ok(()),
        };
        Err(SyntaxError::new(self.current.span(), message).help(
            "to leave where it fails, put it in parentheses: `(if a then b else c) else return x`",
        ))
    }

    /// The statement `value` begins: a binding, `condition else otherwise`,
    /// or a value.
    fn statement_after(&mut self, value: ExprId) -> Parsed<Written> {
        if self.eat(Kind::Eq).is_some() {
            let bound = self.expr()?;
            if self.peek() == Kind::KwElse {
                return Err(SyntaxError::new(
                    self.current.span(),
                    "a binding takes no `else`",
                )
                .help("to leave where a test fails, write the test on a line of its own: `c else return x`"));
            }
            return Ok(Written::Binding {
                pattern: value,
                value: bound,
            });
        }
        if self.eat(Kind::KwElse).is_some() {
            let otherwise = self.return_expr()?;
            return Ok(Written::Else {
                span: self.tree[value].span.through(self.tree[otherwise].span),
                condition: value,
                early_return: otherwise,
            });
        }
        Ok(Written::Value(value))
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

    /// `name: "text"`, or `name: {…}` of packages, each `name: "path"`.
    fn header_field(&mut self) -> Parsed<HeaderField> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let (value, close) = if self.eat(Kind::LBrace).is_some() {
            let dependencies = self
                .separated(
                    Empty::Allowed,
                    |kind| kind == Kind::Ident,
                    "a name",
                    |parser| {
                        let named = parser.bump();
                        parser.expect(Kind::Colon, "`:`")?;
                        let (path, close) = parser.text("a path")?;
                        Ok(Dependency {
                            span: named.span().through(close),
                            name: name(named),
                            path,
                        })
                    },
                )?
                .items;
            let close = self.expect(Kind::RBrace, "`}`")?;
            (
                HeaderValue::Packages(self.tree.run(&dependencies)),
                close.span(),
            )
        } else {
            self.note("`{`");
            let (text, close) = self.text("a string")?;
            (HeaderValue::Text(text), close)
        };
        Ok(HeaderField {
            span: named.span().through(close),
            name: name(named),
            value,
        })
    }

    /// A string of plain text, no splices: its text's spans, and where it
    /// closes.
    fn text(&mut self, what: &'static str) -> Parsed<(Run<Span>, Span)> {
        self.expect(Kind::StrStart, what)?;
        let mut text = Vec::new();
        while let Some(part) = self.eat(Kind::StrText) {
            text.push(part.span());
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        Ok((self.tree.run(&text), close.span()))
    }

    fn import(&mut self) -> Parsed<ImportDecl> {
        let start = self.bump();
        let mut path = vec![name(self.expect(Kind::Ident, "a name")?)];
        while self.eat(Kind::Dot).is_some() {
            path.push(name(self.expect(Kind::Ident, "a name")?));
        }
        self.expect(Kind::LBrace, "`{`")?;
        let exposures = self
            .separated(Empty::Allowed, is_name, "a name", |parser| {
                let exported = parser.bump();
                let constructors = parser.eat(Kind::DotStar).is_some();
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
            exposures: self.tree.run(&exposures),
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
                    constructors: parser.eat(Kind::DotStar).is_some(),
                })
            })?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(ExportsDecl {
            span: start.span().through(close.span()),
            exports: self.tree.run(&exports),
        })
    }

    fn any_name(&mut self) -> Parsed<Token> {
        if is_name(self.peek()) {
            Ok(self.bump())
        } else {
            self.note("a name");
            Err(self.fail())
        }
    }

    /// `typed`: what follows a `:`.
    fn typed(&mut self) -> Parsed<Typed> {
        let (parameters, result) = self.signature()?;
        let constraints = match self.peek() {
            Kind::KwWhere => Some(self.constraints()?),
            _ => None,
        };
        let methods = match self.peek() {
            Kind::DotParen => {
                self.bump();
                let mut lines = Vec::new();
                self.lines(Enclosing::MethodBlock, |_, line, span| {
                    lines.push(Read { line, span });
                });
                let close = self.expect(Kind::RParen, "`)`")?;
                Some(MethodBlock {
                    lines,
                    end: close.span(),
                })
            }
            _ => None,
        };
        Ok(Typed {
            parameters,
            result,
            constraints,
            methods,
        })
    }

    /// A signature's `type`: a function type's parameters and result, or the
    /// result alone.
    fn signature(&mut self) -> Parsed<(Run<TypeId>, TypeId)> {
        let (parameters, result) = self.function()?;
        Ok((parameters.unwrap_or_default(), result))
    }

    /// `types`: one or more.
    fn types(&mut self) -> Parsed<Run<TypeId>> {
        Ok(self.listed_types()?.items)
    }

    /// Types parted by commas, one or more, held as one run, and whether a
    /// comma follows the last.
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

    /// `constraints`: after `where`, constraints parted by commas. A comma
    /// never ends a line, so a list of one constraint to a line is one
    /// line, and the last takes no comma: the line would run on.
    fn constraints(&mut self) -> Parsed<WhereList> {
        self.bump();
        let mut constraints = vec![self.constraint()?];
        while let Some(comma) = self.eat(Kind::Comma) {
            let member = self.peek() == Kind::Ident
                && self
                    .tokens
                    .get(self.at + 1)
                    .is_some_and(|next| next.kind == Kind::Dot);
            if self.peek() != Kind::TypeIdent && !member {
                return Err(SyntaxError::new(
                    comma.span(),
                    "a `where` list's last constraint takes no comma: the line runs on into \
                     the next",
                ));
            }
            constraints.push(self.constraint()?);
        }
        self.note("`,`");
        self.constrained(&constraints)
    }

    /// `constraint`: an alias applied, `Name(a)`, or a member's type,
    /// `a.member : type`.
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
            self.note("a constraint");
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
        let (parameters, result) = self.signature()?;
        Ok(Constraint::Member {
            span: variable.span().through(self.tree[result].span()),
            variable: name(variable),
            member: name(member),
            parameters,
            result,
        })
    }

    /// Constraints and where they end, if there are any.
    fn constrained(&mut self, constraints: &[Constraint]) -> Parsed<WhereList> {
        let end = constraints.last().map(Constraint::span).ok_or_else(|| {
            self.note("a constraint");
            self.fail()
        })?;
        Ok(WhereList {
            constraints: self.tree.run(constraints),
            end,
        })
    }

    /// `type`.
    fn ty(&mut self) -> Parsed<TypeId> {
        let start = self.current.span();
        Ok(match self.function()? {
            (None, ty) => ty,
            (Some(parameters), result) => self.tree.add_type(Type::Function {
                span: start.through(self.tree[result].span()),
                parameters,
                result,
            }),
        })
    }

    /// `type`: an operand, and the parameters it is if an arrow follows.
    fn function(&mut self) -> Parsed<(Option<Run<TypeId>>, TypeId)> {
        let operand = self.type_operand()?;
        if self.eat(Kind::Arrow).is_none() {
            self.note("`->`");
            return Ok((None, self.alone(operand)?));
        }
        let parameters = match operand {
            Operand::Listed { members, .. } => members,
            Operand::One(ty) => self.tree.run(&[ty]),
        };
        let result = self.type_operand()?;
        Ok((Some(parameters), self.alone(result)?))
    }

    /// A type operand with no arrow after it: parenthesized, one type
    /// grouped or a tuple.
    fn alone(&mut self, operand: Operand) -> Parsed<TypeId> {
        match operand {
            Operand::One(ty) => Ok(ty),
            Operand::Listed {
                members,
                span,
                trailing,
            } => match members.len() {
                1 if !trailing => Ok(self.tree.get(members, 0)),
                1 => Err(one_tuple(span)),
                _ => Ok(self.tree.add_type(Type::Tuple { span, members })),
            },
        }
    }

    /// `type-operand`.
    fn type_operand(&mut self) -> Parsed<Operand> {
        Ok(Operand::One(match self.peek() {
            Kind::TypeIdent => {
                let head = self.bump();
                let (arguments, end) = self.type_arguments(head.span())?;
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
                self.note_type_starts();
                return Err(self.fail());
            }
        }))
    }

    /// `[A, B(x)]`: a tag row's constructors, or with `*`, `[A, *]`, open
    /// to tags a caller's row holds besides.
    fn variants(&mut self) -> Parsed<TypeId> {
        let ReadRow {
            members: constructors,
            open,
            span,
        } = self.row(&TAGS, |parser| {
            let head = parser.bump();
            let (fields, end) = parser.type_arguments(head.span())?;
            let constructor = ConstructorDecl {
                name: name(head),
                fields,
            };
            Ok((constructor, head.span().through(end)))
        })?;
        let constructors = self.tree.run(&constructors);
        Ok(self.tree.add_type(Type::Variants {
            span,
            constructors,
            open,
        }))
    }

    /// `{x: A}`, or `{x: A, *}`, open to more fields.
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
            Ok((field, written))
        })?;
        let fields = self.tree.run(&fields);
        Ok(self.tree.add_type(Type::Record { span, fields, open }))
    }

    /// A row's members, each read by `member` with where it is written,
    /// then its `*` if it is open: whether it is, and where it stands.
    fn row<T>(
        &mut self,
        row: &Row,
        mut member: impl FnMut(&mut Self) -> Parsed<(T, Span)>,
    ) -> Parsed<ReadRow<T>> {
        let open = self.bump();
        let mut written = Vec::new();
        let mut each = |parser: &mut Self| {
            let (one, span) = member(parser)?;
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
        let mut after = false;
        if star.is_some() && self.eat(Kind::Comma).is_some() && self.is_member_start(row) {
            after = true;
            self.separated(Empty::Allowed, row.begins, row.member, &mut each)?;
        }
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

    /// Whether a member of `row` begins here, after its `*`: a field's name
    /// only with its `:`, as `{x: A, *r}` is a rest named where none is.
    fn is_member_start(&self, row: &Row) -> bool {
        (row.begins)(self.peek()) && (!row.named || self.tokens[self.at + 1].kind == Kind::Colon)
    }

    /// What is wrong with a row's `*`, if anything: members `after` it, a
    /// second `*` after `star`, or a `*` with no comma before it; and how to
    /// write the row whose members are `written`.
    fn misplaced_star(
        &self,
        row: &Row,
        star: Option<Token>,
        after: bool,
        written: &[Span],
    ) -> Option<SyntaxError> {
        let here = self.current;
        let at_star = match here.kind {
            Kind::Star => true,
            Kind::Apart => here.text(self.source) == "*",
            _ => false,
        };
        let (Row { what, contents, .. }, [open, close]) = (row, row.brackets);
        let (place, message) = match star {
            Some(star) if after => (
                star,
                format!("a {what}'s `*` comes after all its {contents}"),
            ),
            Some(_) if at_star => (here, format!("a {what} holds one `*`, written last")),
            None if at_star => (
                here,
                format!("a {what}'s `*` follows its {contents} after a comma"),
            ),
            _ => return None,
        };
        let help = if written.is_empty() {
            format!("for any {contents}, write `{open}*{close}`")
        } else {
            let members: Vec<_> = written.iter().map(|span| span.text(self.source)).collect();
            format!(
                "for these {contents} or any others, write `{open}{}, *{close}`",
                members.join(", ")
            )
        };
        Some(SyntaxError::new(place.span(), message).help(help))
    }

    /// A type name's arguments, `(A, B)`, if it is given any, and where it
    /// ends, from `end` where it is given none.
    fn type_arguments(&mut self, end: Span) -> Parsed<(Run<TypeId>, Span)> {
        if self.eat(Kind::CallParen).is_none() {
            return Ok((Run::empty(), end));
        }
        let arguments = self.types()?;
        let close = self.expect(Kind::RParen, "`)`")?;
        Ok((arguments, close.span()))
    }

    /// `expr`: operands and the infix operators between them, each binding
    /// as tight as its level and its left side first.
    fn expr(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::KwIf => self.if_(),
            Kind::KwReturn => Err(self.misplaced_return("return x")),
            _ => self.binary(0),
        }
    }

    /// Why `return_text` stands where only a value may: it leaves by a line of
    /// its own, after its condition.
    fn misplaced_return(&self, return_text: &str) -> SyntaxError {
        SyntaxError::new(
            self.current.span(),
            format!(
                "a body leaves only by a leaving line, `if c {return_text}` or `c else {return_text}`, \
                 or by an arm, `P {return_text}`"
            ),
        )
    }

    fn binary(&mut self, looser: u8) -> Parsed<ExprId> {
        let left = self.operand()?;
        self.binary_from(left, looser)
    }

    /// The operators binding looser than nothing tighter than `looser`
    /// after `left`, an operand already read.
    fn binary_from(&mut self, mut left: ExprId, looser: u8) -> Parsed<ExprId> {
        loop {
            if self.peek() == Kind::KwIs && IS > looser {
                left = self.is(left)?;
                continue;
            }
            let Some((level, op)) = infix(self.peek()).filter(|(level, _)| *level > looser) else {
                return Ok(left);
            };
            let token = self.bump();
            let right = match op {
                BinaryOp::Xor => self.binary(AND)?,
                // What would go on from its one operand is unordered with
                // it, and meets it in this loop.
                BinaryOp::ShiftLeft | BinaryOp::ShiftRight => self.operand()?,
                _ => self.binary(level)?,
            };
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
            let span = self.tree[left].span.through(self.tree[right].span);
            left = self.add(span, ExprKind::Binary { op, left, right });
        }
    }

    /// Why `a ^ b & c` and `x << 3 | y` are refused: `^` has no order with
    /// `&` and `|`, and a shift none with arithmetic, `&`, `|`, `^` or
    /// another shift, so they take parentheses together, each grouping
    /// offered with the operands as written where they are short. A shift
    /// does not chain, and `x << a << b` is offered as the one grouping a
    /// chain would have read.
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
        let [a, b, c] = if short { written } else { ["a", "b", "c"] };
        let message = if before == op {
            format!("`{first}` does not chain: write `({a} {first} {b}) {second} {c}`")
        } else {
            format!(
                "`{first}` and `{second}` need parentheses together: \
                 write `({a} {first} {b}) {second} {c}` or `{a} {first} ({b} {second} {c})`"
            )
        };
        SyntaxError::new(token.span(), message)
    }

    /// The first token at or after `offset` that is not a line's end: the
    /// operator after an operand ending there.
    fn token_after(&self, offset: u32) -> Token {
        let at = self.tokens.partition_point(|token| token.end <= offset);
        self.tokens[at..]
            .iter()
            .copied()
            .find(|token| token.kind != Kind::Newline)
            .expect("the text ends with a token")
    }

    /// `value is pattern`: one operand after `is`, which is the pattern.
    /// What would go on from it, another `is` or an operator binding
    /// tighter, is refused rather than read as a test of a `Bool`.
    fn is(&mut self, value: ExprId) -> Parsed<ExprId> {
        self.bump();
        let written = self.operand()?;
        let next = self.current;
        let start = self.tree[value].span;
        if let ExprKind::Arms(arms) = self.tree[written].kind {
            let span = start.through(self.tree[written].span);
            return Ok(self.add(span, ExprKind::Match(value, arms)));
        }
        let pattern = lines::pattern(&mut self.tree, written, self.source)?;
        let span = start.through(self.tree[pattern].span());
        if next.kind == Kind::KwIs {
            return Err(SyntaxError::new(
                next.span(),
                "a test is not tested again: join tests with `&`, as `a is P & b is Q`",
            ));
        }
        if infix(next.kind).is_some_and(|(level, _)| level > IS) {
            return Err(SyntaxError::new(
                next.span(),
                "a test answers a `Bool`: to compare it, put it in parentheses, `(x is P) == y`",
            ));
        }
        Ok(self.add(span, ExprKind::Is(value, pattern)))
    }

    /// `operand`: prefixes, a primary, and its postfixes.
    fn operand(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Minus => {
                let token = self.bump();
                let value = self.operand()?;
                Ok(self.negated(token, value))
            }
            Kind::Bang => {
                let token = self.bump();
                let value = self.operand()?;
                Ok(self.unary(UnaryOp::Not, token, value))
            }
            Kind::EqEq => self.equal(),
            _ => {
                let value = self.primary()?;
                self.postfix(value)
            }
        }
    }

    /// `value`'s postfixes: calls, `?` and members.
    fn postfix(&mut self, mut value: ExprId) -> Parsed<ExprId> {
        loop {
            value = match self.peek() {
                Kind::CallParen => {
                    let (arguments, end) = self.arguments()?;
                    let span = self.tree[value].span.through(end);
                    self.add(span, ExprKind::Call(value, arguments))
                }
                Kind::Question => {
                    let question = self.bump();
                    let span = self.tree[value].span.through(question.span());
                    self.add(span, ExprKind::Try(value))
                }
                Kind::Dot => self.member(value)?,
                Kind::LParen => return Err(self.apart_call()),
                _ => return Ok(value),
            };
        }
    }

    /// `==name`, a pattern's: a value equal to the name.
    fn equal(&mut self) -> Parsed<ExprId> {
        let equals = self.bump();
        let name = self.expect(Kind::Ident, "a name to compare with")?;
        Ok(self.add(
            equals.span().through(name.span()),
            ExprKind::Equal(Name(name.span())),
        ))
    }

    /// A `(` apart from the operand before it, which would have called it.
    fn apart_call(&self) -> SyntaxError {
        SyntaxError::new(
            self.current.span(),
            "a call's `(` touches what it calls: `f(x)`",
        )
        .help("a loop's body follows `do`: `while c do (`")
    }

    /// `.name`, or `.name(arguments)`, of `value`.
    fn member(&mut self, value: ExprId) -> Parsed<ExprId> {
        self.bump();
        let member = self.any_name()?;
        let start = self.tree[value].span;
        if self.peek() != Kind::CallParen {
            return Ok(self.add(
                start.through(member.span()),
                ExprKind::Member(value, name(member)),
            ));
        }
        let (arguments, end) = self.arguments()?;
        Ok(self.add(
            start.through(end),
            ExprKind::Method {
                receiver: value,
                name: name(member),
                arguments,
            },
        ))
    }

    /// A call's arguments, and where they end.
    fn arguments(&mut self) -> Parsed<(Run<ExprId>, Span)> {
        self.bump();
        let arguments = self
            .exprs(
                Empty::Allowed,
                |kind| matches!(kind, Kind::Bar | Kind::Dot) || can_begin_expr(kind),
                "an expression",
                |parser| match parser.peek() {
                    Kind::Bar => parser.lambda(),
                    Kind::Dot => parser.section(),
                    _ => parser.expr(),
                },
            )?
            .items;
        let close = self.expect(Kind::RParen, "`)`")?;
        Ok((arguments, close.span()))
    }

    /// `.name…`, a section: a lambda of one parameter it does not write,
    /// the receiver a chain of members goes on from. `.trim().len()` is
    /// `|x| x.trim().len()`. It stops before an operator, which is refused
    /// with the method or the lambda to write. The parameter is named by
    /// the dot itself, which no name written can be.
    fn section(&mut self) -> Parsed<ExprId> {
        let dot = self.current;
        if matches!(self.tokens[self.at + 1].kind, Kind::Number | Kind::Decimal) {
            return Err(SyntaxError::new(
                dot.span().through(self.tokens[self.at + 1].span()),
                "a section names a field or a method: a tuple is taken apart by a \
                 pattern, `|(first, _)| first`",
            ));
        }
        let parameter = Name(dot.span());
        let receiver = self.add(dot.span(), ExprKind::Name(parameter));
        let member = self.member(receiver)?;
        let body = self.postfix(member)?;
        if infix(self.peek()).is_some() || self.peek() == Kind::KwIs {
            let operator = self.current;
            let whole = self.binary_from(body, 0).ok();
            return Err(self.operator_after_section(operator, body, whole));
        }
        let span = dot.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Section(body)))
    }

    /// Why a section meets an operator: it is a chain of members. The
    /// argument is offered as a lambda, and where one operator joins the
    /// chain to what follows, as that operator's method.
    fn operator_after_section(
        &self,
        operator: Token,
        chain: ExprId,
        whole: Option<ExprId>,
    ) -> SyntaxError {
        let spelled_at = operator.text(self.source);
        let error = SyntaxError::new(
            operator.span(),
            format!("a section is a chain of members, and stops before `{spelled_at}`"),
        );
        // What goes on past the chain may read the argument again, as a
        // second section would, or be too long to offer whole.
        let Some(whole) = whole.filter(|&whole| {
            let written = self.tree[whole].span.text(self.source);
            !written.contains('\n') && written.len() <= 60
        }) else {
            return error
                .help("write a lambda, `|x| x.…`, which reads its argument as often as it likes");
        };
        let written = self.tree[whole].span.text(self.source);
        // The lambda's parameter, a name the argument does not use.
        let used = |name: &&str| {
            written
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| word == *name)
        };
        let name = ["x", "it", "value"]
            .into_iter()
            .find(|name| !used(name))
            .unwrap_or("parameter");
        let lambda = format!("|{name}| {name}{written}");
        let chain = self.tree[chain].span;
        let method = match self.tree[whole].kind {
            ExprKind::Binary { op, left, right } if self.tree[left].span == chain => {
                method_of(op, self.tree[right].span.text(self.source))
            }
            _ => None,
        };
        match method {
            Some(call) => error.help(format!(
                "write the method, `{}.{call}`, or the lambda, `{lambda}`",
                chain.text(self.source)
            )),
            None => error.help(format!("write the lambda, `{lambda}`")),
        }
    }

    /// `|x, Some(y)| body`: its parameters are operands, being no `or`,
    /// each the pattern it spells.
    fn lambda(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let parameters = self
            .exprs(Empty::Refused, can_begin_expr, "a pattern", Self::operand)?
            .items;
        self.expect(Kind::Bar, "`|`")?;
        let body = self.expr()?;
        let patterns = lines::patterns(&mut self.tree, parameters, self.source)?;
        let span = open.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Lambda(patterns, body)))
    }

    /// `primary`.
    fn primary(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Number | Kind::Char => self.numeral(),
            Kind::Wild => {
                let token = self.bump();
                if self.eat(Kind::DotDot).is_none() {
                    return Ok(self.atom(token, ExprKind::Wild));
                }
                let (end, span) = self.range_end()?;
                Ok(self.add(
                    token.span().through(span),
                    ExprKind::Range { start: None, end },
                ))
            }
            Kind::Ident | Kind::TypeIdent | Kind::EffectIdent => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Name(name(token))))
            }
            Kind::Decimal => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Number(numeral(token))))
            }
            Kind::StrStart => self.string(),
            Kind::KwIf => Err(SyntaxError::new(
                self.current.span(),
                "an `if` takes everything after its `else`, so as an operand it is \
                 written in parentheses: `(if c then a else b)`",
            )),
            Kind::LParen => self.parenthesized(),
            Kind::LBracket => self.list(),
            Kind::LBrace => self.record(),
            _ => {
                self.note("an expression");
                Err(self.fail())
            }
        }
    }

    /// `if condition then yes else no`, its `else` as far as an expression
    /// goes, so it begins an expression and is no operand.
    fn if_(&mut self) -> Parsed<ExprId> {
        let keyword = self.bump();
        let condition = self.expr()?;
        self.if_after(keyword, condition)
    }

    /// The ternary after its condition.
    fn if_after(&mut self, keyword: Token, condition: ExprId) -> Parsed<ExprId> {
        self.expect(Kind::KwThen, "`then`")?;
        let yes = self.expr()?;
        self.expect(Kind::KwElse, "`else`")?;
        let no = self.expr()?;
        let span = keyword.span().through(self.tree[no].span);
        Ok(self.add(span, ExprKind::If { condition, yes, no }))
    }

    /// A numeral, or a range from it.
    fn numeral(&mut self) -> Parsed<ExprId> {
        let start = self.bump();
        if self.eat(Kind::DotDot).is_none() {
            return Ok(self.atom(start, ExprKind::Number(numeral(start))));
        }
        let (end, span) = self.range_end()?;
        let start = Bound {
            numeral: numeral(start),
            negative: false,
        };
        Ok(self.add(
            start.numeral.span.through(span),
            ExprKind::Range {
                start: Some(start),
                end,
            },
        ))
    }

    /// `range-end`: a numeral, negated or not, or `_` for no end.
    fn range_end(&mut self) -> Parsed<(Option<Bound>, Span)> {
        if let Some(wild) = self.eat(Kind::Wild) {
            return Ok((None, wild.span()));
        }
        let minus = self.eat(Kind::Minus);
        match self.peek() {
            Kind::Number | Kind::Char => {
                let end = self.bump();
                let span =
                    minus.map_or_else(|| end.span(), |minus| minus.span().through(end.span()));
                Ok((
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
                self.note("the range's last numeral");
                Err(self.fail())
            }
        }
    }

    /// After `(` and one expression, the next token says which: `,` a
    /// tuple, `=` or a line's end a block, and `)` one value grouped.
    fn parenthesized(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let first = self.statement()?;
        match self.peek() {
            Kind::Comma => {
                let first = value_of(&self.tree, first, "a tuple's member")?;
                self.tuple(open, first)
            }
            // `->` too, for the arm to say it wants `then`.
            Kind::KwThen | Kind::KwIf | Kind::KwReturn | Kind::Arrow => {
                let first = value_of(&self.tree, first, "an arm's pattern")?;
                self.arms(open, first)
            }
            Kind::Newline => self.lines_from(open, first),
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

    /// Arms a line apiece, after the first one's pattern, for an `is`.
    fn arms(&mut self, open: Token, first: ExprId) -> Parsed<ExprId> {
        let mark = self.stacks.arms.len();
        let arm = self.arm(first)?;
        self.stacks.arms.push(arm);
        while self.eat(Kind::Newline).is_some() {
            let pattern = self.expr()?;
            let arm = self.arm(pattern)?;
            self.stacks.arms.push(arm);
        }
        self.note("a new line");
        let close = self.expect(Kind::RParen, "`)`")?;
        let arms = finish(&mut self.tree, &mut self.stacks.arms, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::Arms(arms)))
    }

    /// An arm after its pattern: its guard, if any, and its value after
    /// `then`, or how it leaves, as an `if`'s condition takes either.
    fn arm(&mut self, written: ExprId) -> Parsed<Arm> {
        let guard = match self.eat(Kind::KwIf) {
            Some(_) => Some(self.expr()?),
            None => None,
        };
        let body = match self.peek() {
            Kind::KwReturn => self.return_expr()?,
            Kind::Arrow => {
                return Err(SyntaxError::new(
                    self.current.span(),
                    "an arm's value follows `then`, as an `if`'s does: `P then value`",
                )
                .help("an arm may leave instead: `P return value`, `P continue` or `P break`"));
            }
            _ => {
                self.note("`if`");
                self.note("`return`");
                self.expect(Kind::KwThen, "`then`")?;
                self.expr()?
            }
        };
        let pattern = lines::pattern(&mut self.tree, written, self.source)?;
        Ok(Arm {
            pattern,
            guard,
            body,
        })
    }

    /// The rest of a tuple, after its first member.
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
            return Err(one_tuple(span));
        }
        Ok(self.add(span, ExprKind::Tuple(members)))
    }

    /// The rest of a block, after its first line.
    fn lines_from(&mut self, open: Token, first: Written) -> Parsed<ExprId> {
        let mark = self.stacks.statements.len();
        self.stacks.statements.push(first);
        while self.eat(Kind::Newline).is_some() {
            let statement = self.statement()?;
            self.stacks.statements.push(statement);
        }
        // A clause's `->` and a signature's `:` stand in no block: this one
        // ran on into the next item, never closed.
        if matches!(self.peek(), Kind::Arrow | Kind::Colon) {
            return Err(SyntaxError::new(
                open.span(),
                "this `(` is not closed: its block runs on into the next item",
            )
            .label("opened here"));
        }
        self.note("a new line");
        let close = self.expect(Kind::RParen, "`)`")?;
        let lines =
            lines::statements(&mut self.tree, &self.stacks.statements[mark..], self.source)?;
        self.stacks.statements.truncate(mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::Block(lines)))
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
                Kind::SpliceStart => {
                    self.bump();
                    let value = self.expr()?;
                    let width = match self.eat(Kind::Colon) {
                        Some(_) => Some(self.width()?),
                        None => None,
                    };
                    self.stacks.parts.push(StringPart::Splice(value, width));
                    self.expect(Kind::SpliceEnd, "`}`")?;
                }
                _ => break,
            }
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        let parts = finish(&mut self.tree, &mut self.stacks.parts, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::String(parts)))
    }

    /// A splice's width after its `:`: an alignment, then a count.
    fn width(&mut self) -> Parsed<Width> {
        let align = match self.peek() {
            Kind::Lt => Align::Left,
            Kind::Gt => Align::Right,
            _ => {
                for what in ["`<`", "`>`"] {
                    self.note(what);
                }
                return Err(self.fail());
            }
        };
        self.bump();
        let columns = self.expect(Kind::Number, "a numeral for the width")?;
        Ok(Width {
            align,
            columns: numeral(columns),
        })
    }

    fn list(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let Listed {
            items: elements,
            trailing,
        } = self.exprs(Empty::Allowed, can_begin_expr, "an expression", Self::expr)?;
        let rest = match self.rest(elements.is_empty() || trailing)? {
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
            |kind| kind == Kind::Ident,
            "a name",
            Self::field,
        )?;
        let fields = finish(&mut self.tree, &mut self.stacks.fields, mark);
        let base = self.rest(fields.is_empty() || trailing)?;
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

    /// A record's field, `name: value` or a name alone, its own value. A
    /// path, `a.b`, names a field of a field, which only an update
    /// replaces.
    fn field(&mut self) -> Parsed<()> {
        let field = self.bump();
        let names = self.stacks.names.len();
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
                return Err(SyntaxError::new(
                    field.span().through(last),
                    "a field of a field is given its value: `{a.b: value, *base}`",
                ));
            }
        };
        self.stacks.fields.push(Field { path, value });
        Ok(())
    }

    /// `rest`, where one may stand: `*rest`, or `*` alone, a pattern's
    /// rest it does not name.
    fn rest(&mut self, may: bool) -> Parsed<Option<ExprId>> {
        if !may {
            return Ok(None);
        }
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

    /// A list's rest and the elements after its comma, if any: `*front, a,
    /// b` is a list ending in `a` and `b`.
    fn ending(&mut self, front: ExprId) -> Parsed<ExprId> {
        let last = self
            .exprs(Empty::Allowed, can_begin_expr, "an expression", Self::expr)?
            .items;
        if last.is_empty() {
            return Ok(front);
        }
        let end = self.tree.get(last, last.len() - 1);
        let span = self.tree[front].span.through(self.tree[end].span);
        Ok(self.add(span, ExprKind::Ending(front, last)))
    }

    /// Hold the type `token` names, applied to `arguments`, ending at `end`.
    fn named_type(&mut self, token: Token, arguments: Run<TypeId>, end: Span) -> TypeId {
        self.tree.add_type(Type::Named {
            span: token.span().through(end),
            name: name(token),
            arguments,
        })
    }

    /// Hold an expression written at `span`.
    fn add(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.tree.add(Expr { span, kind })
    }

    /// Hold an expression `token` is alone.
    fn atom(&mut self, token: Token, kind: ExprKind) -> ExprId {
        self.add(token.span(), kind)
    }

    /// `-` and what it negates. A range whose first end it is held to,
    /// `-3..5`, takes it as that end's sign.
    fn negated(&mut self, token: Token, value: ExprId) -> ExprId {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Range {
                start: Some(start),
                end,
            } if !start.negative && start.numeral.span.start == token.span().end => self.add(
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

/// What lists being read hold so far, each kind on a stack of its own: a
/// list's members are pushed as they are read, above those of any list it
/// is inside, and held in the tree as one run once it ends.
#[derive(Default)]
struct Stacks {
    exprs: Vec<ExprId>,
    arms: Vec<Arm>,
    fields: Vec<Field>,
    names: Vec<Name>,
    parts: Vec<StringPart>,
    statements: Vec<Written>,
    types: Vec<TypeId>,
}

impl Stacks {
    /// How many each holds, to go back to where a line was refused.
    const fn marks(&self) -> Marks {
        Marks {
            exprs: self.exprs.len(),
            arms: self.arms.len(),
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
        self.fields.truncate(marks.fields);
        self.names.truncate(marks.names);
        self.parts.truncate(marks.parts);
        self.statements.truncate(marks.statements);
    }
}

/// How long each of the [`Stacks`] is.
#[derive(Clone, Copy, Debug)]
struct Marks {
    exprs: usize,
    arms: usize,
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

/// What a list read holds, and whether a comma follows its last item.
#[derive(Clone, Copy, Debug)]
struct Listed<T> {
    items: T,
    trailing: bool,
}

/// What a line is read inside: the file, or a type's method block.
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

/// An operator with no order beside another, and its two sides.
#[derive(Clone, Copy, Debug)]
struct Unordered {
    op: BinaryOp,
    left: ExprId,
    right: ExprId,
}

/// Hold what `stack` holds above `mark` as one run, and take it off.
fn finish<T: Pooled>(tree: &mut Tree, stack: &mut Vec<T>, mark: usize) -> Run<T> {
    let run = tree.run(&stack[mark..]);
    stack.truncate(mark);
    run
}

/// A type operand: parenthesized types, which are a function type's
/// parameters where an arrow follows, or one type.
#[derive(Clone, Copy)]
enum Operand {
    Listed {
        members: Run<TypeId>,
        span: Span,
        trailing: bool,
    },
    One(TypeId),
}

/// The value `line` is, where `what` must be one: a binding and a leaving
/// line stand only as a block's lines.
fn value_of(tree: &Tree, line: Written, what: &str) -> Parsed<ExprId> {
    let (span, kind) = match line {
        Written::Value(value) => return Ok(value),
        Written::Binding { pattern, value } => {
            (tree[pattern].span.through(tree[value].span), "a binding")
        }
        Written::Else { span, .. } | Written::If { span, .. } => (span, "a leaving line"),
    };
    Err(
        SyntaxError::new(span, format!("{what} is a value, and this is {kind}"))
            .label("a block's line")
            .help("a binding and a leaving line each stand on a block's line of their own"),
    )
}

fn one_tuple(span: Span) -> SyntaxError {
    SyntaxError::new(
        span,
        "a tuple has at least two members: write `(a)` to group one",
    )
}

fn name(token: Token) -> Name {
    Name(token.span())
}

fn numeral(token: Token) -> Numeral {
    Numeral {
        span: token.span(),
        kind: match token.kind {
            Kind::Char => NumeralKind::Character,
            Kind::Decimal => NumeralKind::Decimal,
            _ => NumeralKind::Number,
        },
    }
}

/// The operator written last in `expression` without parentheses, on its
/// right edge, that has no order with `op`, as the operator it is and its
/// two sides: what `op` written after `expression` stands beside. A
/// comparison orders what is on either side of it.
fn nearest_unordered(tree: &Tree, expression: ExprId, op: BinaryOp) -> Option<Unordered> {
    // Parenthesized, it is a group, and orders what is in it.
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

/// The shift `expression` is, without parentheses, where it has no order
/// with `op` written before it, as the operator it is and its two sides. A
/// shift binds tighter than `&`, `|` and `^`, so one on their right is
/// taken in with its operands; one a comparison takes in is ordered by it.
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

/// Whether an operator works its operands into a value of their kind:
/// arithmetic, a shift, `&`, `|` or `^`, and not a comparison.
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

const fn is_bitwise(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Xor)
}

const fn is_shift(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight)
}

/// Whether `before` and `after` have no order, and take parentheses
/// together: `^` beside `&` or `|`, and a shift beside arithmetic, `&`,
/// `|`, `^` or a shift.
const fn is_unordered(before: BinaryOp, after: BinaryOp) -> bool {
    if is_bitwise(before) && is_bitwise(after) {
        return matches!(before, BinaryOp::Xor) != matches!(after, BinaryOp::Xor);
    }
    (is_shift(before) || is_shift(after)) && combines_values(before) && combines_values(after)
}

/// How an operator is written.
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

/// The method an operator calls, applied to `right` as written: `a > b` is
/// `a.cmp(b).gt()`. `&` and `|` are left out, since as methods they lose
/// the choice of whether their right side runs.
fn method_of(op: BinaryOp, right: &str) -> Option<String> {
    let named = |method: &str| Some(format!("{method}({right})"));
    let ordered = |view: &str| Some(format!("cmp({right}).{view}()"));
    match op {
        BinaryOp::Add => named("add"),
        BinaryOp::Subtract => named("sub"),
        BinaryOp::Multiply => named("mul"),
        BinaryOp::Divide => named("div"),
        BinaryOp::Remainder => named("mod"),
        BinaryOp::Xor => named("xor"),
        BinaryOp::ShiftLeft => named("shift_left"),
        BinaryOp::ShiftRight => named("shift_right"),
        BinaryOp::Equal => named("equals"),
        BinaryOp::NotEqual => Some(format!("equals({right}).not()")),
        BinaryOp::Less => ordered("lt"),
        BinaryOp::LessEqual => ordered("le"),
        BinaryOp::Greater => ordered("gt"),
        BinaryOp::GreaterEqual => ordered("ge"),
        BinaryOp::And | BinaryOp::Or => None,
    }
}

/// How a prefix spelled `text`, standing apart, is written.
fn apart(text: &str) -> &'static str {
    match text {
        "!" => "`!` touches what it negates: `!ready`",
        "==" => {
            "`==` touches the name a pattern compares with, `[x, ==limit]`, and stands apart between two values, `a == b`"
        }
        "*" => {
            "`*` touches the rest it takes, `[x, *rest]`, and stands apart between two values, `a * b`"
        }
        _ => "`-` touches what it negates, `-3`, and stands apart between two values, `x - 3`",
    }
}
