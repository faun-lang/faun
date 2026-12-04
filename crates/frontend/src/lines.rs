//! From a file's lines to its items, a line apiece.
//!
//! The grammar reads a line as a name and its arguments, and what the token
//! after them says the line is: `: type` declares, `= value` names a value,
//! and `-> value` is a clause. A pattern is written as the expression that
//! would build what it matches, so a clause's arguments, a lambda's
//! parameters and a block's bindings are read as expressions and made
//! patterns here, once the line has said they are ones. A body of several lines is a block, and a `where` list's
//! constraints are parted by commas, so each line is one item whole.
//!
//! An expression may hold what only a pattern can, `_`, a range, or a rest
//! with nothing after its `*`, since it is read before anyone knows which it
//! is; such a form is refused wherever it stays an expression.

use super::ast::{
    AliasDecl, BinaryOp, Binding, Body, Bound, Clause, Constraint, ConstraintAliasDecl, DataDecl,
    DataRepresentation, Example, Expect, ExportsDecl, Expr, ExprId, ExprKind, HeaderDecl,
    ImportDecl, Item, MethodItem, Name, NumeralKind, Pattern, PatternField, PatternId, Run,
    SignatureDecl, Span, StringPart, Tree, Type, UnaryOp,
};
use super::diagnostic::Advised;
use super::grammar::SyntaxError;

/// One line of a file or of a method block, as the grammar reads it.
#[derive(Debug)]
pub(crate) enum Line {
    Header(HeaderDecl),
    Import(ImportDecl),
    Exports(ExportsDecl),
    /// `expect` and what it expects.
    Expect(Span, ExprId),
    /// `head if guard -> body`.
    Clause {
        head: ExprId,
        guard: Option<ExprId>,
        body: ExprId,
    },
    /// `name = value`.
    Value(ExprId, ExprId),
    /// `head : ...`: a signature or a data declaration.
    Typed(ExprId, Typed),
    /// `Name = type`.
    Alias(ExprId, Type),
    /// `Name(a) = where constraints`.
    Constraints(ExprId, (Vec<Constraint>, Span)),
}

/// `: parameters -> result where constraints .(methods)`.
#[derive(Debug)]
pub(crate) struct Typed {
    pub(crate) parameters: Vec<Type>,
    pub(crate) result: Type,
    pub(crate) constraints: Option<(Vec<Constraint>, Span)>,
    pub(crate) methods: Option<(Vec<Line>, Span)>,
}

impl Typed {
    /// Where what it says ends.
    fn end(&self) -> Span {
        self.methods.as_ref().map_or_else(
            || {
                self.constraints
                    .as_ref()
                    .map_or_else(|| self.result.span(), |constraints| constraints.1)
            },
            |methods| methods.1,
        )
    }
}

/// A line of a block: a value, or `pattern = value`.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Statement {
    Value(ExprId),
    Binding(ExprId, ExprId),
    /// `condition else otherwise`, written at `span`.
    Else(Span, ExprId, ExprId),
    /// `if condition out`, written at `span`.
    If(Span, ExprId, ExprId),
}

/// Whether `name` is a type's or a constructor's.
pub(crate) fn is_type_name(name: Name, source: &str) -> bool {
    name.is_capitalised(source)
}

/// Refuse what the grammar read but no expression may be, in the clauses
/// of `items`: a pattern-only form left in an expression, a leave where
/// none may stand, or a body that throws a value away.
///
/// # Errors
///
/// The first such expression, in the order the items are written.
pub(crate) fn validate(items: &[Item], tree: &mut Tree, source: &str) -> Result<(), SyntaxError> {
    tree.find_suspects();
    // A clause is walked only where it holds an expression it may be
    // refused for.
    let checked = |clause: &Clause| {
        if tree.suspect_within(clause.span) {
            clause_expressions(tree, clause, source)
        } else {
            Ok(())
        }
    };
    let walked = items.iter().try_for_each(|item| match item {
        Item::Clause(clause) | Item::Expect(Expect { clause, .. }) => checked(clause),
        Item::Data(data) => data.methods.iter().try_for_each(|method| match method {
            MethodItem::Clause(clause) => checked(clause),
            MethodItem::Signature(_) => Ok(()),
        }),
        _ => Ok(()),
    });
    tree.forget_suspects();
    walked
}

/// Items from lines, a line apiece, each given as it is read.
pub(crate) struct Grouping<'s> {
    source: &'s str,
    /// The type whose method block these lines are, which holds only
    /// signatures, clauses and their examples.
    owner: Option<Name>,
    items: Vec<Item>,
    /// The definition the last item was, or an example of, and where that
    /// item ends: what an `expect` directly beneath is an example of.
    above: Option<(Name, u32)>,
}

impl<'s> Grouping<'s> {
    pub(crate) const fn new(source: &'s str, owner: Option<Name>) -> Self {
        Self {
            source,
            owner,
            items: Vec::new(),
            above: None,
        }
    }

    fn group(mut self, tree: &mut Tree, lines: Vec<Line>) -> Result<Vec<Item>, SyntaxError> {
        self.items.reserve(lines.len());
        for line in lines {
            self.line(tree, line)?;
        }
        Ok(self.items)
    }

    /// The items made so far.
    pub(crate) fn items(self) -> Vec<Item> {
        self.items
    }

    /// Make `line` an item, or its examples one.
    pub(crate) fn line(&mut self, tree: &mut Tree, line: Line) -> Result<(), SyntaxError> {
        match line {
            Line::Header(header) => self.item(header.span, Item::Header(header)),
            Line::Import(import) => self.item(import.span, Item::Import(import)),
            Line::Exports(exports) => self.item(exports.span, Item::Exports(exports)),
            Line::Expect(keyword, value) => self.expect(tree, keyword, value),
            Line::Clause { head, guard, body } => self.clause(tree, head, guard, body),
            Line::Value(head, value) => self.value(tree, head, value),
            Line::Typed(head, typed) => self.typed(tree, head, typed),
            Line::Alias(head, ty) => {
                let span = tree[head].span.through(ty.span());
                let (name, params) = self.type_head(tree, head)?;
                self.item(
                    span,
                    Item::Alias(AliasDecl {
                        span,
                        name,
                        params: params.unwrap_or_default(),
                        ty,
                    }),
                )
            }
            Line::Constraints(head, constraints) => self.constraint_alias(tree, head, constraints),
        }
    }

    /// `expect value`, an example of the definition directly above where
    /// there is one, as an `expect` in a method block must be.
    fn expect(&mut self, tree: &Tree, keyword: Span, value: ExprId) -> Result<(), SyntaxError> {
        let body = body_of(tree, value);
        let example_of = self.example_of(keyword);
        if self.owner.is_some() && example_of.is_none() {
            return Err(SyntaxError::new(
                keyword,
                "an `expect` in a method block is an example of the method above it",
            )
            .help("write it directly beneath the method's clauses, with no blank line between, or after the block"));
        }
        self.item(
            keyword,
            Item::Expect(Expect {
                clause: Clause {
                    span: keyword.through(tree[body.result].span),
                    name: Name(keyword),
                    patterns: Run::empty(),
                    guard: None,
                    body,
                },
                example_of,
            }),
        )
    }

    /// A clause: its head's name and patterns, its guard, and its body.
    fn clause(
        &mut self,
        tree: &mut Tree,
        head: ExprId,
        guard: Option<ExprId>,
        value: ExprId,
    ) -> Result<(), SyntaxError> {
        let (name, arguments) = self.clause_head(tree, head)?;
        if arguments.is_empty() {
            let text = name.text(self.source);
            let message = if text.ends_with('!') {
                "a definition of no parameters is a value, and a value is no effect".to_owned()
            } else {
                format!("a definition of no parameters is a value: `{text} = ...`")
            };
            return Err(SyntaxError::new(name.0, message));
        }
        let body = body_of(tree, value);
        let patterns = parameters(tree, name, arguments, self.source)?;
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(tree[body.result].span),
                name,
                patterns,
                guard,
                body,
            }),
        )
    }

    /// A value, `name = value`: a definition of no parameters.
    fn value(&mut self, tree: &Tree, head: ExprId, value: ExprId) -> Result<(), SyntaxError> {
        let Expr { span, kind } = tree[head];
        let ExprKind::Name(name) = kind else {
            return Err(SyntaxError::new(
                span,
                "a value is named by one name: `name = ...`",
            ));
        };
        let text = name.text(self.source);
        if text.ends_with('!') {
            return Err(SyntaxError::new(
                span,
                "a value is no effect: its name takes no `!`",
            ));
        }
        let body = body_of(tree, value);
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(tree[body.result].span),
                name,
                patterns: Run::empty(),
                guard: None,
                body,
            }),
        )
    }

    fn constraint_alias(
        &mut self,
        tree: &Tree,
        head: ExprId,
        (constraints, end): (Vec<Constraint>, Span),
    ) -> Result<(), SyntaxError> {
        let span = tree[head].span;
        let (name, Some(parameters)) = self.type_head(tree, head)? else {
            return Err(SyntaxError::new(
                span,
                "a constraint alias takes parameters: `Name(a) = where ...`",
            ));
        };
        self.item(
            span,
            Item::Constraints(ConstraintAliasDecl {
                span: span.through(end),
                name,
                parameters,
                constraints,
            }),
        )
    }

    /// Add `item`, which a method block may not hold unless it is a
    /// signature, a clause or an example.
    fn item(&mut self, span: Span, item: Item) -> Result<(), SyntaxError> {
        if self.owner.is_some()
            && !matches!(item, Item::Signature(_) | Item::Clause(_) | Item::Expect(_))
        {
            return Err(SyntaxError::new(
                span,
                "a method block holds signatures, clauses and examples",
            ));
        }
        self.above = match &item {
            Item::Clause(clause) => Some((clause.name, clause.span.end)),
            Item::Data(data) => Some((data.name, data.span.end)),
            Item::Expect(Expect {
                clause,
                example_of: Some(example),
            }) => Some((example.name, clause.span.end)),
            _ => None,
        };
        self.items.push(item);
        Ok(())
    }

    /// The definition an `expect` written at `keyword` is an example of:
    /// the one whose last line, or the last line of an example of it, is
    /// directly above, with no blank line between. A comment between, or
    /// the end of a block, keeps them together.
    fn example_of(&self, keyword: Span) -> Option<Example> {
        let (name, end) = self.above?;
        let between = Span {
            start: end,
            end: keyword.start,
        }
        .text(self.source);
        let lines: Vec<&str> = between.split('\n').collect();
        // The first is the rest of the line above, and the last what comes
        // before `expect` on its own.
        let inner = lines.get(1..lines.len() - 1)?;
        inner
            .iter()
            .all(|line| !line.trim().is_empty())
            .then_some(Example {
                owner: self.owner,
                name,
            })
    }

    /// A clause's name and what it is applied to: `name(patterns)`.
    fn clause_head(&self, tree: &Tree, head: ExprId) -> Result<(Name, Run<ExprId>), SyntaxError> {
        let Expr { span, kind } = tree[head];
        if let ExprKind::Call(callee, arguments) = kind
            && let ExprKind::Name(name) = tree[callee].kind
            && !is_type_name(name, self.source)
        {
            return Ok((name, arguments));
        }
        Err(SyntaxError::new(
            span,
            "a clause begins with its name and its patterns: `name(patterns) -> ...`",
        ))
    }

    /// The name `expr` is, where it is a type's.
    fn type_name(&self, tree: &Tree, expr: ExprId) -> Option<Name> {
        match tree[expr].kind {
            ExprKind::Name(name) if is_type_name(name, self.source) => Some(name),
            _ => None,
        }
    }

    /// A type's name and its parameters, if it is written with any:
    /// `Name`, or `Name(a, b)`.
    fn type_head(
        &self,
        tree: &Tree,
        head: ExprId,
    ) -> Result<(Name, Option<Vec<Name>>), SyntaxError> {
        let Expr { span, kind } = tree[head];
        if let Some(name) = self.type_name(tree, head) {
            return Ok((name, None));
        }
        let ExprKind::Call(callee, arguments) = kind else {
            return Err(SyntaxError::new(
                span,
                "a type's name, and its parameters if it has any",
            ));
        };
        let Some(name) = self.type_name(tree, callee) else {
            return Err(SyntaxError::new(
                span,
                "a type's name, and its parameters if it has any",
            ));
        };
        let parameters = tree[arguments]
            .iter()
            .map(|&argument| match tree[argument].kind {
                ExprKind::Name(parameter)
                    if !is_type_name(parameter, self.source)
                        && !parameter.is_effect(self.source) =>
                {
                    Ok(parameter)
                }
                _ => Err(SyntaxError::new(
                    tree[argument].span,
                    "a type's parameter is a lowercase name",
                )),
            })
            .collect::<Result<_, _>>()?;
        Ok((name, Some(parameters)))
    }

    /// A signature or a data declaration, as its head is a term's name or
    /// a type's.
    fn typed(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<(), SyntaxError> {
        let Expr { span, kind } = tree[head];
        let callee = match kind {
            ExprKind::Call(callee, _) => Some(tree[callee].kind),
            _ => None,
        };
        match (kind, callee) {
            (ExprKind::Name(name), _) if !is_type_name(name, self.source) => {
                if let Some((_, block)) = typed.methods {
                    return Err(SyntaxError::new(block, "only a type has a method block"));
                }
                let span = span.through(typed.end());
                let constraints = typed
                    .constraints
                    .map_or_else(Vec::new, |constraints| constraints.0);
                self.item(
                    span,
                    Item::Signature(SignatureDecl {
                        span,
                        name,
                        parameters: typed.parameters,
                        result: typed.result,
                        constraints,
                    }),
                )
            }
            // `f(x) : T` mixes a signature with a definition's head.
            (_, Some(ExprKind::Name(name))) if !is_type_name(name, self.source) => {
                let name = name.text(self.source);
                Err(SyntaxError::new(span, "a signature names the function without its parameters")
                    .help(format!(
                        "write `{name} : ...` with the parameters' types, and the parameters where it is defined, `{name}(...) -> ...`"
                    )))
            }
            _ => self.data(tree, head, typed),
        }
    }

    /// `Name(a) : type .(methods)`: a data declaration, whose type in
    /// brackets is its constructors.
    fn data(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<(), SyntaxError> {
        let span = tree[head].span.through(typed.end());
        let (name, params) = self.type_head(tree, head)?;
        if let Some(parameter) = typed.parameters.first() {
            return Err(SyntaxError::new(
                parameter.span(),
                "a type is represented by one type, not a function of some",
            ));
        }
        if let Some((_, constraints)) = typed.constraints {
            return Err(SyntaxError::new(
                constraints,
                "a type takes no `where` constraints",
            ));
        }
        // A method's examples are the module's expectations, written in
        // the block only to be beside it: they follow the type.
        let mut examples = Vec::new();
        let mut methods = Vec::new();
        if let Some((lines, _)) = typed.methods {
            for item in Grouping::new(self.source, Some(name)).group(tree, lines)? {
                match item {
                    Item::Signature(signature) => methods.push(MethodItem::Signature(signature)),
                    Item::Clause(clause) => methods.push(MethodItem::Clause(clause)),
                    Item::Expect(expect) => examples.push(expect),
                    _ => unreachable!("a method block holds signatures, clauses and examples"),
                }
            }
        }
        let representation = representation(typed.result)?;
        self.item(
            span,
            Item::Data(DataDecl {
                span,
                name,
                params: params.unwrap_or_default(),
                representation,
                methods,
            }),
        )?;
        self.items.extend(examples.into_iter().map(Item::Expect));
        Ok(())
    }
}

/// What a data declaration's type makes it: a sum of the constructors in
/// brackets, or a wrapper of any other type.
fn representation(result: Type) -> Result<DataRepresentation, SyntaxError> {
    match result {
        // A declared type's constructors are all it has: no caller adds
        // to them.
        Type::Variants {
            span, open: true, ..
        } => Err(SyntaxError::new(span, "a declared type's tags are its own")
            .help("write a row with `*` where it is taken, in a signature")),
        Type::Variants { constructors, .. } => Ok(DataRepresentation::Sum(constructors)),
        wrapped => Ok(DataRepresentation::Wrapper(wrapped)),
    }
}

/// The body a clause's or an `expect`'s value makes: a block's lines, or
/// the value alone.
fn body_of(tree: &Tree, value: ExprId) -> Body {
    match tree[value].kind {
        ExprKind::Block(body) => body,
        _ => Body {
            bindings: Run::empty(),
            result: value,
        },
    }
}

/// A block of its lines: the last, a value, is its answer, and each before
/// it binds a pattern, or `_` where it is a value asked for what it does.
/// Whether such a value is an effect, as only one may be, is asked once the
/// items are made ([`thrown_away`]). Where a line leaves, it holds the
/// lines after it, which go on where it does, those taken apart the same
/// way; where none come after, the block answers `{}`.
///
/// # Errors
///
/// A binding whose head is no pattern.
pub(crate) fn body(
    tree: &mut Tree,
    lines: &[Statement],
    source: &str,
) -> Result<Body, SyntaxError> {
    let leaving = lines
        .iter()
        .position(|line| matches!(line, Statement::Else(..) | Statement::If(..)));
    let (bound, result) = match leaving {
        Some(at) => (
            &lines[..at],
            held(tree, lines[at], &lines[at + 1..], source)?,
        ),
        None => match lines.split_last() {
            Some((&Statement::Value(value), before)) => (before, value),
            // The whole of the line it answers after, a binding's pattern
            // too, where a mismatch is told.
            last => {
                let span = match last.map(|(line, _)| *line) {
                    Some(Statement::Binding(bound, value)) => {
                        tree[bound].span.through(tree[value].span)
                    }
                    line => line.map_or_else(Span::default, |line| statement_span(tree, line)),
                };
                let nothing = tree.add(Expr {
                    span,
                    kind: ExprKind::Record(Run::empty()),
                });
                (lines, nothing)
            }
        },
    };
    let bindings = tree.reserve(bound.len());
    for (at, &line) in bound.iter().enumerate() {
        let binding = binding(tree, line, source)?;
        tree.set(bindings, at, binding);
    }
    Ok(Body { bindings, result })
}

/// A leaving line, holding `rest`, the lines after it.
fn held(
    tree: &mut Tree,
    line: Statement,
    rest: &[Statement],
    source: &str,
) -> Result<ExprId, SyntaxError> {
    let span = statement_span(tree, line);
    let rest_body = body(tree, rest, source)?;
    if rest.is_empty() {
        // A block answering `{}` after its last line, which is this one.
        tree.expr_mut(rest_body.result).span = span;
    }
    let span = span.through(tree[rest_body.result].span);
    let kind = match line {
        Statement::Else(_, condition, otherwise) => ExprKind::Else {
            condition,
            otherwise,
            rest: rest_body,
        },
        Statement::If(_, condition, out) => ExprKind::Leave {
            condition,
            out,
            rest: rest_body,
        },
        _ => unreachable!("the line found leaves"),
    };
    Ok(tree.add(Expr { span, kind }))
}

/// Whether a line's value is one that goes on with nothing: arms, or an
/// `if` whose branches each answer `{}`, as a block of bindings does.
fn goes_on(tree: &Tree, value: ExprId) -> bool {
    match tree[value].kind {
        ExprKind::Match(..) => true,
        ExprKind::If(_, yes, no) => answers_nothing(tree, yes) && answers_nothing(tree, no),
        _ => false,
    }
}

/// Whether a branch answers `{}`: written so, or a block whose answer is.
fn answers_nothing(tree: &Tree, branch: ExprId) -> bool {
    match tree[branch].kind {
        ExprKind::Record(fields) => fields.is_empty(),
        ExprKind::Block(body) => answers_nothing(tree, body.result),
        _ => goes_on(tree, branch),
    }
}

/// A block's line before its last as a binding: a value on a line of its
/// own is thrown away, but arms there go on with nothing, so each that does
/// not leave answers `{}`, and so does an `if` whose branches only bind.
fn binding(tree: &mut Tree, line: Statement, source: &str) -> Result<Binding, SyntaxError> {
    match line {
        Statement::Value(value) if goes_on(tree, value) => Ok(Binding {
            pattern: tree.add_pattern(Pattern::Record {
                span: tree[value].span,
                fields: Run::empty(),
                open: false,
            }),
            value,
            discarded: false,
        }),
        Statement::Value(value) => Ok(Binding {
            pattern: tree.add_pattern(Pattern::Wild(tree[value].span)),
            value,
            discarded: true,
        }),
        Statement::Binding(bound, value) => Ok(Binding {
            pattern: pattern(tree, bound, source)?,
            value,
            discarded: false,
        }),
        Statement::Else(..) | Statement::If(..) => {
            unreachable!("a leaving line holds the lines after it")
        }
    }
}

/// Where `line` was written.
fn statement_span(tree: &Tree, line: Statement) -> Span {
    match line {
        Statement::Value(value) | Statement::Binding(_, value) => tree[value].span,
        Statement::Else(span, ..) | Statement::If(span, ..) => span,
    }
}

/// Refuse a line of a body whose value nothing keeps, unless it is a call
/// written as an effect, its failure passed on with `?` or not, or a `dbg`,
/// a line of its own for what it writes under `--debug`.
fn thrown_away(tree: &Tree, body: Body, source: &str) -> Result<(), SyntaxError> {
    for binding in tree[body.bindings]
        .iter()
        .filter(|binding| binding.discarded)
    {
        let value = binding.value;
        let mut called = value;
        while let ExprKind::Try(tried) = tree[called].kind {
            called = tried;
        }
        let effect = match tree[called].kind {
            ExprKind::Call(head, _) => matches!(tree[head].kind, ExprKind::Name(name)
                if name.is_effect(source) || name.text(source) == "dbg"),
            ExprKind::Method(_, name, _) => name.is_effect(source),
            _ => false,
        };
        if !effect {
            return Err(SyntaxError::new(
                tree[value].span,
                "this value is worked out and then thrown away",
            )
            .label("unused")
            .help("remove the line, or bind the value to a name if you need it"));
        }
    }
    Ok(())
}

/// A clause's parameters: patterns, and also names ending `!`, each an
/// effectful callback the clause is handed and calls as an effect. Only an
/// effect takes one, since calling it is one, and only as a whole
/// parameter, never inside a pattern, as a lambda's or a binding's.
fn parameters(
    tree: &mut Tree,
    clause: Name,
    exprs: Run<ExprId>,
    source: &str,
) -> Result<Run<PatternId>, SyntaxError> {
    let patterns = tree.reserve(exprs.len());
    for at in 0..exprs.len() {
        let expr = tree.get(exprs, at);
        let Expr { span, kind } = tree[expr];
        let parameter = match kind {
            ExprKind::Name(name) if name.is_effect(source) => {
                if !clause.is_effect(source) {
                    return Err(SyntaxError::new(
                        span,
                        format!(
                            "`{}` is pure, so it takes no effectful callback `{}`: name it `{}!` \
                             to make it an effect",
                            clause.text(source),
                            name.text(source),
                            clause.text(source)
                        ),
                    ));
                }
                tree.add_pattern(Pattern::Bind(name))
            }
            _ => pattern(tree, expr, source)?,
        };
        tree.set(patterns, at, parameter);
    }
    Ok(patterns)
}

/// The patterns `exprs` spell.
pub(crate) fn patterns(
    tree: &mut Tree,
    exprs: Run<ExprId>,
    source: &str,
) -> Result<Run<PatternId>, SyntaxError> {
    let patterns = tree.reserve(exprs.len());
    for at in 0..exprs.len() {
        let pattern = pattern(tree, tree.get(exprs, at), source)?;
        tree.set(patterns, at, pattern);
    }
    Ok(patterns)
}

/// The pattern `expr` spells: the expression that would build what it
/// matches.
///
/// # Errors
///
/// An expression no pattern is spelled as.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each expression a pattern is spelled as"
)]
pub(crate) fn pattern(
    tree: &mut Tree,
    expr: ExprId,
    source: &str,
) -> Result<PatternId, SyntaxError> {
    let Expr { span, kind } = tree[expr];
    let not_a_pattern = || {
        SyntaxError::new(
            span,
            format!(
                "`{}` is not a pattern: a pattern is a name, `_`, a constructor, a literal, \
                 a range, a list, a record or a tuple",
                span.text(source)
            ),
        )
    };
    let constructor = |tree: &mut Tree, qualifier: Option<Name>, name: Name, fields| {
        if !is_type_name(name, source) {
            return Err(not_a_pattern());
        }
        let fields = patterns(tree, fields, source)?;
        Ok(Pattern::Constructor {
            span,
            qualifier,
            name,
            fields,
        })
    };
    let qualifier = |tree: &Tree, receiver: ExprId| match tree[receiver].kind {
        ExprKind::Name(qualifier) if is_type_name(qualifier, source) => Some(qualifier),
        _ => None,
    };
    let made = match kind {
        ExprKind::Wild => Pattern::Wild(span),
        ExprKind::Equal(name) => Pattern::Equal { span, name },
        ExprKind::Name(name) if is_type_name(name, source) => {
            constructor(tree, None, name, Run::empty())?
        }
        ExprKind::Name(name) if name.is_effect(source) => return Err(not_a_pattern()),
        ExprKind::Name(name) => Pattern::Bind(name),
        ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => Pattern::Number {
            span,
            numeral,
            negative: false,
        },
        ExprKind::Unary(UnaryOp::Negate, value) => match tree[value].kind {
            ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => Pattern::Number {
                span,
                numeral,
                negative: true,
            },
            _ => return Err(not_a_pattern()),
        },
        ExprKind::Range(None, None) => {
            return Err(SyntaxError::new(
                span,
                "`_.._` bounds nothing: it is the wildcard `_`",
            ));
        }
        ExprKind::Range(start, end) => {
            if start.zip(end).is_some_and(|(start, end)| {
                // A malformed end is told when literals are validated.
                bound_value(start, source)
                    .zip(bound_value(end, source))
                    .is_some_and(|(start, end)| start > end)
            }) {
                let message = format!("the range `{}` is reversed", span.text(source));
                return Err(SyntaxError::new(span, message)
                    .label("matches nothing")
                    .note("a range runs up, from its start to its end"));
            }
            Pattern::Range { span, start, end }
        }
        ExprKind::String(parts) => {
            let texts = tree.reserve(parts.len());
            for at in 0..parts.len() {
                match tree.get(parts, at) {
                    StringPart::Text(text) => tree.set(texts, at, text),
                    StringPart::Splice(splice, _) => {
                        return Err(SyntaxError::new(
                            tree[splice].span,
                            "a string pattern is text alone, with no `${...}`",
                        ));
                    }
                }
            }
            Pattern::String { span, parts: texts }
        }
        ExprKind::List(elements, rest) => {
            let elements = patterns(tree, elements, source)?;
            let rest = rest.map(|rest| pattern(tree, rest, source)).transpose()?;
            Pattern::List {
                span,
                elements,
                rest,
            }
        }
        ExprKind::Ending(front, last) => {
            let front = pattern(tree, front, source)?;
            let last = patterns(tree, last, source)?;
            Pattern::Ending { span, front, last }
        }
        ExprKind::Record(fields) => record(tree, span, fields, false, source)?,
        ExprKind::Update(fields, base) => {
            if !matches!(tree[base].kind, ExprKind::Wild) {
                return Err(SyntaxError::new(
                    tree[base].span,
                    "a record pattern names no rest: `{x, *}` matches any other fields",
                ));
            }
            record(tree, span, fields, true, source)?
        }
        ExprKind::Tuple(members) => Pattern::Tuple {
            span,
            members: patterns(tree, members, source)?,
        },
        ExprKind::Call(callee, fields) if !fields.is_empty() => match tree[callee].kind {
            ExprKind::Name(name) => constructor(tree, None, name, fields)?,
            _ => return Err(not_a_pattern()),
        },
        ExprKind::Member(receiver, name) => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, Run::empty())?,
            None => return Err(not_a_pattern()),
        },
        ExprKind::Method(receiver, name, fields) if !fields.is_empty() => {
            match qualifier(tree, receiver) {
                Some(qualifier) => constructor(tree, Some(qualifier), name, fields)?,
                None => return Err(not_a_pattern()),
            }
        }
        // The whole value named, and taken apart.
        ExprKind::Is(value, inner) => match tree[value].kind {
            ExprKind::Name(name) if !is_type_name(name, source) => Pattern::As {
                span,
                name,
                pattern: inner,
            },
            _ => {
                return Err(SyntaxError::new(
                    tree[value].span,
                    "in a pattern, `is` names the whole value: a name stands on its left",
                ));
            }
        },
        ExprKind::Binary(BinaryOp::Or, left, right) => {
            let mut alternatives = Vec::new();
            for side in [left, right] {
                let side = pattern(tree, side, source)?;
                match tree[side] {
                    Pattern::Or {
                        alternatives: more, ..
                    } => alternatives.extend_from_slice(&tree[more]),
                    _ => alternatives.push(side),
                }
            }
            Pattern::Or {
                span,
                alternatives: tree.run(&alternatives),
            }
        }
        _ => return Err(not_a_pattern()),
    };
    Ok(tree.add_pattern(made))
}

/// A record pattern of `fields`, each one name: a path is an update's.
fn record(
    tree: &mut Tree,
    span: Span,
    fields: Run<super::ast::Field>,
    open: bool,
    source: &str,
) -> Result<Pattern, SyntaxError> {
    if tree[fields].iter().any(|field| field.path.len() != 1) {
        return Err(SyntaxError::new(
            span,
            "a pattern takes a field of a field apart by nesting: `{a: {b, *}, *}`",
        ));
    }
    let made = tree.reserve(fields.len());
    for at in 0..fields.len() {
        let field = tree.get(fields, at);
        let name = tree.get(field.path, 0);
        let pattern = pattern(tree, field.value, source)?;
        tree.set(made, at, PatternField { name, pattern });
    }
    Ok(Pattern::Record {
        span,
        fields: made,
        open,
    })
}

/// Refuse a pattern-only form left in a clause's expressions, and a value
/// a body throws away.
fn clause_expressions(tree: &Tree, clause: &Clause, source: &str) -> Result<(), SyntaxError> {
    if let Some(guard) = clause.guard {
        expression(tree, guard, source, false)?;
    }
    body_expressions(tree, clause.body, source)
}

fn body_expressions(tree: &Tree, body: Body, source: &str) -> Result<(), SyntaxError> {
    thrown_away(tree, body, source)?;
    for binding in &tree[body.bindings] {
        expression(tree, binding.value, source, true)?;
    }
    expression(tree, body.result, source, true)
}

/// Refuse a pattern-only form anywhere in `expr`, and a leaving arm where
/// `expr` is not the `whole` of a line's value, or a branch of one.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each kind of expression, to reach every one it holds"
)]
fn expression(tree: &Tree, expr: ExprId, source: &str, whole: bool) -> Result<(), SyntaxError> {
    let Expr { span, kind } = tree[expr];
    match kind {
        ExprKind::Wild => Err(SyntaxError::new(span, "`_` stands only in a pattern")),
        ExprKind::Equal(_) => Err(SyntaxError::new(
            span,
            format!(
                "`{}` stands only in a pattern, where it matches a value equal to the name",
                span.text(source)
            ),
        )
        .help("to compare two values, write `==` between them")),
        ExprKind::Range(..) => Err(SyntaxError::new(span, "a range stands only in a pattern")),
        ExprKind::Ending(..) => Err(SyntaxError::new(
            span,
            "a list's rest stands last where the list is built",
        )
        .note("`[*front, last]` only takes a list apart")
        .help("build it with `front.append(last)`")),
        ExprKind::List(_, Some(rest)) if matches!(tree[rest].kind, ExprKind::Wild) => {
            Err(SyntaxError::new(
                tree[rest].span,
                "a list's rest names what follows: `[a, *rest]`",
            ))
        }
        ExprKind::Update(_, base) if matches!(tree[base].kind, ExprKind::Wild) => {
            Err(SyntaxError::new(
                tree[base].span,
                "a record's rest names the record it updates: `{x: 1, *base}`",
            ))
        }
        ExprKind::Lambda(_, body) => expression(tree, body, source, true),
        ExprKind::Block(body) => body_expressions(tree, body, source),
        ExprKind::Binary(operator @ (BinaryOp::And | BinaryOp::Or), left, right) => {
            if operator == BinaryOp::Or
                && is_test(tree, left)
                && is_constructor(tree, right, source)
            {
                return Err(SyntaxError::new(
                    tree[right].span,
                    "alternatives after `is` are grouped, or `|` reads as an or of a test",
                )
                .label("taken as a `Bool`")
                .help("write the alternatives in parentheses: `x is (A | B)`"));
            }
            if let Some(span) = passed_on(tree, right) {
                return Err(SyntaxError::new(
                    span,
                    "the right of `&` or `|` may not be worked out, so `?` does not leave from it",
                )
                .label("would leave here")
                .help("bind it with `?` on a line before, and use the name here"));
            }
            tree.try_for_each_child(expr, |inner| expression(tree, inner, source, false))
        }
        ExprKind::Arms(arms) => Err(SyntaxError::new(
            tree[arms]
                .first()
                .map_or(span, |arm| tree[arm.pattern].span()),
            "arms stand after an `is`, which says what they match: `value is (P then a` … `)`",
        )),
        // An arm is a branch, which may leave where a line could.
        ExprKind::Match(value, arms) => {
            expression(tree, value, source, false)?;
            for arm in &tree[arms] {
                if let Some(guard) = arm.guard {
                    expression(tree, guard, source, false)?;
                }
                let leaves = matches!(tree[arm.body].kind, ExprKind::Return(_));
                if leaves && !whole {
                    return Err(SyntaxError::new(
                        tree[arm.body].span,
                        "an arm leaves only where its `is` is a line's value, or a body's answer",
                    )
                    .help(
                        "bind what the `is` answers on a line of its own, and use the name here",
                    ));
                }
                if leaves {
                    left_by(tree, arm.body, source)?;
                } else {
                    expression(tree, arm.body, source, whole)?;
                }
            }
            Ok(())
        }
        // A branch may leave, as a body may.
        ExprKind::If(condition, yes, no) => {
            expression(tree, condition, source, false)?;
            expression(tree, yes, source, whole)?;
            expression(tree, no, source, whole)
        }
        // What the condition binds, the leave sees; the lines after it
        // answer where it fails.
        ExprKind::Else {
            condition,
            otherwise: out,
            rest,
        }
        | ExprKind::Leave {
            condition,
            out,
            rest,
        } => {
            expression(tree, condition, source, false)?;
            left_by(tree, out, source)?;
            body_expressions(tree, rest, source)
        }
        ExprKind::Return(_) => Err(SyntaxError::new(
            span,
            "`return` stands only in a leaving line, `c else return x` or `if c return x`, \
             or an arm, `P return x`",
        )),
        _ => tree.try_for_each_child(expr, |inner| expression(tree, inner, source, false)),
    }
}

/// Refuse a pattern-only form in what `leave` leaves with.
fn left_by(tree: &Tree, leave: ExprId, source: &str) -> Result<(), SyntaxError> {
    match tree[leave].kind {
        ExprKind::Return(value) => expression(tree, value, source, true),
        _ => Err(SyntaxError::new(
            tree[leave].span,
            "a leaving line leaves by `return` a value",
        )),
    }
}

/// Whether `expr` is a test, or a chain of `&` ending in one.
fn is_test(tree: &Tree, expr: ExprId) -> bool {
    match tree[expr].kind {
        ExprKind::Is(..) => true,
        ExprKind::Binary(BinaryOp::And, _, right) => is_test(tree, right),
        _ => false,
    }
}

/// Whether `expr` names a constructor, alone or applied: what an
/// alternative after `is` would be.
fn is_constructor(tree: &Tree, expr: ExprId, source: &str) -> bool {
    match tree[expr].kind {
        ExprKind::Name(name) => is_type_name(name, source),
        ExprKind::Call(head, _) => is_constructor(tree, head, source),
        _ => false,
    }
}

/// Where `expr` passes a failure on with `?` from the clause it stands in:
/// a `?` in a lambda answers the lambda, so one there is not.
fn passed_on(tree: &Tree, expr: ExprId) -> Option<Span> {
    match tree[expr].kind {
        ExprKind::Try(_) => Some(tree[expr].span),
        ExprKind::Lambda(..) => None,
        _ => tree
            .try_for_each_child(expr, |inner| passed_on(tree, inner).map_or(Ok(()), Err))
            .err(),
    }
}

/// The value a range's end is written as, where its numeral reads.
fn bound_value(bound: Bound, source: &str) -> Option<num_bigint::BigInt> {
    let magnitude =
        num_bigint::BigInt::from(crate::literal::magnitude(bound.numeral, source).ok()?);
    Some(if bound.negative {
        -magnitude
    } else {
        magnitude
    })
}
