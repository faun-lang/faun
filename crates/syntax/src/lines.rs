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
    AliasDecl, BinaryOp, Bound, Clause, Constraint, ConstraintAliasDecl, DataDecl,
    DataRepresentation, Example, Expect, ExportsDecl, Expr, ExprId, ExprKind, HeaderDecl,
    ImportDecl, Item, MethodItem, Name, NumeralKind, Pattern, PatternField, PatternId, Run,
    SignatureDecl, Span, Statement, StringPart, Tree, Type, TypeId, UnaryOp,
};
use super::error::{Advised, SyntaxError};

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
    Value {
        head: ExprId,
        value: ExprId,
    },
    /// `head : ...`: a signature or a data declaration.
    Typed(ExprId, Typed),
    /// `Name = type`.
    Alias(ExprId, TypeId),
    /// `Name(a) = where constraints`.
    Constraints(ExprId, WhereList),
}

/// A `where` list's constraints, and where the last one ends.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WhereList {
    pub(crate) constraints: Run<Constraint>,
    pub(crate) end: Span,
}

/// A line as read, or `None` where it could not be, and where it is
/// written.
#[derive(Debug)]
pub(crate) struct Read {
    pub(crate) line: Option<Line>,
    pub(crate) span: Span,
}

#[derive(Debug)]
pub(crate) struct MethodBlock {
    pub(crate) lines: Vec<Read>,
    pub(crate) end: Span,
}

/// `: parameters -> result where constraints .(methods)`.
#[derive(Debug)]
pub(crate) struct Typed {
    pub(crate) parameters: Run<TypeId>,
    pub(crate) result: TypeId,
    pub(crate) constraints: Option<WhereList>,
    /// The block's lines, and where it ends.
    pub(crate) methods: Option<MethodBlock>,
}

impl Typed {
    /// Where what it says ends.
    fn end(&self, tree: &Tree) -> Span {
        self.methods.as_ref().map_or_else(
            || {
                self.constraints
                    .as_ref()
                    .map_or_else(|| tree[self.result].span(), |constraints| constraints.end)
            },
            |methods| methods.end,
        )
    }
}

/// A line of a block as the grammar reads it, before a binding's head is
/// made the pattern it spells, which is once the block is read.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Written {
    Value(ExprId),
    Binding {
        pattern: ExprId,
        value: ExprId,
    },
    /// `condition else otherwise`, written at `span`.
    Else {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
    /// `if condition out`, written at `span`.
    If {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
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
        if tree.has_suspect_within(clause.span) {
            clause_expressions(tree, clause, source)
        } else {
            Ok(())
        }
    };
    let result = items.iter().try_for_each(|item| match item {
        Item::Clause(clause) | Item::Expect(Expect { clause, .. }) => checked(clause),
        // A type's examples are said after its methods.
        Item::Data(data) => {
            tree[data.methods]
                .iter()
                .try_for_each(|method| match method {
                    MethodItem::Clause(clause) => checked(clause),
                    MethodItem::Signature(_) | MethodItem::Expect(_) | MethodItem::Error(_) => {
                        Ok(())
                    }
                })?;
            tree[data.methods]
                .iter()
                .try_for_each(|method| match method {
                    MethodItem::Expect(Expect { clause, .. }) => checked(clause),
                    MethodItem::Signature(_) | MethodItem::Clause(_) | MethodItem::Error(_) => {
                        Ok(())
                    }
                })
        }
        _ => Ok(()),
    });
    tree.forget_suspects();
    result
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
    above: Option<Above>,
    /// The first line that made no item.
    first_error: Option<SyntaxError>,
}

#[derive(Clone, Copy, Debug)]
struct Above {
    name: Name,
    end: u32,
}

impl<'s> Grouping<'s> {
    pub(crate) const fn new(source: &'s str, owner: Option<Name>) -> Self {
        Self {
            source,
            owner,
            items: Vec::new(),
            above: None,
            first_error: None,
        }
    }

    fn group(mut self, tree: &mut Tree, lines: Vec<Read>) -> Self {
        self.items.reserve(lines.len());
        for Read { line, span } in lines {
            self.add_line(tree, line, span);
        }
        self
    }

    /// The items made, and the first line that made none.
    pub(crate) fn finish(self) -> (Vec<Item>, Option<SyntaxError>) {
        (self.items, self.first_error)
    }

    /// Make `line`, written at `span`, an item: an error item where it
    /// could not be read, or makes none.
    pub(crate) fn add_line(&mut self, tree: &mut Tree, line: Option<Line>, span: Span) {
        match line.map(|line| self.line(tree, line)) {
            Some(Ok(())) => {}
            Some(Err(error)) => {
                self.error_item(span);
                self.first_error.get_or_insert(error);
            }
            None => self.error_item(span),
        }
    }

    /// Make `line` an item.
    fn line(&mut self, tree: &mut Tree, line: Line) -> Result<(), SyntaxError> {
        match line {
            Line::Header(header) => self.item(header.span, Item::Header(header)),
            Line::Import(import) => self.item(import.span, Item::Import(import)),
            Line::Exports(exports) => self.item(exports.span, Item::Exports(exports)),
            Line::Expect(keyword, value) => self.expect(tree, keyword, value),
            Line::Clause { head, guard, body } => self.clause(tree, head, guard, body),
            Line::Value { head, value } => self.value(tree, head, value),
            Line::Typed(head, typed) => self.typed(tree, head, typed),
            Line::Alias(head, ty) => {
                let span = tree[head].span.through(tree[ty].span());
                let (name, params) = self.type_head(tree, head)?;
                self.item(
                    span,
                    Item::Alias(AliasDecl {
                        span,
                        name,
                        params: tree.run(&params.unwrap_or_default()),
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
                    span: keyword.through(tree[value].span),
                    name: Name(keyword),
                    patterns: Run::empty(),
                    guard: None,
                    body: value,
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
        let patterns = parameters(tree, name, arguments, self.source)?;
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(tree[value].span),
                name,
                patterns,
                guard,
                body: value,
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
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(tree[value].span),
                name,
                patterns: Run::empty(),
                guard: None,
                body: value,
            }),
        )
    }

    fn constraint_alias(
        &mut self,
        tree: &mut Tree,
        head: ExprId,
        list: WhereList,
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
                span: span.through(list.end),
                name,
                parameters: tree.run(&parameters),
                constraints: list.constraints,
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
            Item::Clause(clause) => Some(Above {
                name: clause.name,
                end: clause.span.end,
            }),
            Item::Data(data) => Some(Above {
                name: data.name,
                end: data.span.end,
            }),
            Item::Expect(Expect {
                clause,
                example_of: Some(example),
            }) => Some(Above {
                name: example.name,
                end: clause.span.end,
            }),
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
        let Above { name, end } = self.above?;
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
                if let Some(MethodBlock { end: block, .. }) = typed.methods {
                    return Err(SyntaxError::new(block, "only a type has a method block"));
                }
                let span = span.through(typed.end(tree));
                let constraints = typed
                    .constraints
                    .map_or_else(Run::empty, |constraints| constraints.constraints);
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
        let span = tree[head].span.through(typed.end(tree));
        let (name, params) = self.type_head(tree, head)?;
        if let Some(&parameter) = tree[typed.parameters].first() {
            return Err(SyntaxError::new(
                tree[parameter].span(),
                "a type is represented by one type, not a function of some",
            ));
        }
        if let Some(WhereList { end, .. }) = typed.constraints {
            return Err(SyntaxError::new(end, "a type takes no `where` constraints"));
        }
        let methods = typed.methods.map_or_else(Run::empty, |methods| {
            self.methods(tree, name, methods.lines)
        });
        let representation = representation(tree, typed.result)?;
        self.item(
            span,
            Item::Data(DataDecl {
                span,
                name,
                params: tree.run(&params.unwrap_or_default()),
                representation,
                methods,
            }),
        )
    }

    /// The methods of the type `owner`, a line of its block apiece.
    fn methods(&mut self, tree: &mut Tree, owner: Name, lines: Vec<Read>) -> Run<MethodItem> {
        let (items, first_error) = Grouping::new(self.source, Some(owner))
            .group(tree, lines)
            .finish();
        if let Some(first_error) = first_error {
            self.first_error.get_or_insert(first_error);
        }
        let methods: Vec<_> = items
            .into_iter()
            .map(|item| match item {
                Item::Signature(signature) => MethodItem::Signature(signature),
                Item::Clause(clause) => MethodItem::Clause(clause),
                Item::Expect(expect) => MethodItem::Expect(expect),
                Item::Error(span) => MethodItem::Error(span),
                _ => unreachable!("a method block holds signatures, clauses and examples"),
            })
            .collect();
        tree.run(&methods)
    }

    /// A line that could not be read, or made no item, written at `span`.
    fn error_item(&mut self, span: Span) {
        self.items.push(Item::Error(span));
        self.above = None;
    }
}

/// What a data declaration's type makes it: a sum of the constructors in
/// brackets, or a wrapper of any other type.
fn representation(tree: &Tree, result: TypeId) -> Result<DataRepresentation, SyntaxError> {
    match tree[result] {
        // A declared type's constructors are all it has: no caller adds
        // to them.
        Type::Variants {
            span, open: true, ..
        } => Err(SyntaxError::new(span, "a declared type's tags are its own")
            .help("write a row with `*` where it is taken, in a signature")),
        Type::Variants { constructors, .. } => Ok(DataRepresentation::Sum(constructors)),
        _ => Ok(DataRepresentation::Wrapper(result)),
    }
}

/// A block's lines, each binding's head made the pattern it spells.
///
/// # Errors
///
/// A binding whose head is no pattern: the first in the lines after the
/// block's first leaving line, and then the first before it, as the lines
/// after a leaving line are read as what it holds.
pub(crate) fn statements(
    tree: &mut Tree,
    lines: &[Written],
    source: &str,
) -> Result<Run<Statement>, SyntaxError> {
    let statements = tree.reserve(lines.len());
    write_statements(tree, statements, 0, lines, source)?;
    Ok(statements)
}

/// Write `lines` into `statements` from `at`, the lines after the first leaving
/// line before those ahead of it.
fn write_statements(
    tree: &mut Tree,
    statements: Run<Statement>,
    at: usize,
    lines: &[Written],
    source: &str,
) -> Result<(), SyntaxError> {
    let first_return = lines
        .iter()
        .position(|line| matches!(line, Written::Else { .. } | Written::If { .. }));
    let ahead = match first_return {
        Some(first_return) => {
            write_statements(
                tree,
                statements,
                at + first_return + 1,
                &lines[first_return + 1..],
                source,
            )?;
            first_return + 1
        }
        None => lines.len(),
    };
    for (offset, &line) in lines[..ahead].iter().enumerate() {
        let statement = statement(tree, line, source)?;
        tree.set(statements, at + offset, statement);
    }
    Ok(())
}

/// The statement `line` is, a binding's head made the pattern it spells.
fn statement(tree: &mut Tree, line: Written, source: &str) -> Result<Statement, SyntaxError> {
    Ok(match line {
        Written::Value(value) => Statement::Value(value),
        Written::Binding {
            pattern: bound,
            value,
        } => Statement::Binding {
            pattern: pattern(tree, bound, source)?,
            value,
        },
        Written::Else {
            span,
            condition,
            early_return,
        } => Statement::Else {
            span,
            condition,
            early_return,
        },
        Written::If {
            span,
            condition,
            early_return,
        } => Statement::If {
            span,
            condition,
            early_return,
        },
    })
}

/// Refuse a line of a block whose value nothing keeps, unless it is a call
/// written as an effect, its failure passed on with `?` or not, or a `dbg`,
/// a line of its own for what it writes under `--debug`.
fn reject_discarded_values(
    tree: &Tree,
    lines: &[Statement],
    source: &str,
) -> Result<(), SyntaxError> {
    for &line in lines {
        let Statement::Value(value) = line else {
            continue;
        };
        if tree.is_unit_valued(value) {
            continue;
        }
        let mut called = tree.bare(value);
        while let ExprKind::Try(tried) = tree[called].kind {
            called = tree.bare(tried);
        }
        let effect = match tree[called].kind {
            ExprKind::Call(head, _) => matches!(tree[tree.bare(head)].kind, ExprKind::Name(name)
                if name.is_effect(source) || name.text(source) == "dbg"),
            ExprKind::Method { name, .. } => name.is_effect(source),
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
    let built = match kind {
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
        ExprKind::Range {
            start: None,
            end: None,
        } => {
            return Err(SyntaxError::new(
                span,
                "`_.._` bounds nothing: it is the wildcard `_`",
            ));
        }
        ExprKind::Range { start, end } => {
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
        ExprKind::Paren(inner) => Pattern::Paren {
            span,
            pattern: pattern(tree, inner, source)?,
        },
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
        ExprKind::Method {
            receiver,
            name,
            arguments: fields,
        } if !fields.is_empty() => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, fields)?,
            None => return Err(not_a_pattern()),
        },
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
        ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } => {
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
    Ok(tree.add_pattern(built))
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
    let pattern_fields = tree.reserve(fields.len());
    for at in 0..fields.len() {
        let field = tree.get(fields, at);
        let name = tree.get(field.path, 0);
        let pattern = pattern(tree, field.value, source)?;
        tree.set(pattern_fields, at, PatternField { name, pattern });
    }
    Ok(Pattern::Record {
        span,
        fields: pattern_fields,
        open,
    })
}

/// Refuse a pattern-only form left in a clause's expressions, and a value
/// a body throws away.
fn clause_expressions(tree: &Tree, clause: &Clause, source: &str) -> Result<(), SyntaxError> {
    if let Some(guard) = clause.guard {
        expression(tree, guard, source, Placement::Inner)?;
    }
    body_expressions(tree, clause.body, source)
}

fn body_expressions(tree: &Tree, body: ExprId, source: &str) -> Result<(), SyntaxError> {
    match tree[body].kind {
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source),
        _ => expression(tree, body, source, Placement::Whole),
    }
}

/// [`expression`] for a block's lines: those before its first leaving line
/// and what they throw away, then that line, then the lines after it the
/// same way; and the last line, where it is a value, its answer.
fn lines_expressions(tree: &Tree, lines: &[Statement], source: &str) -> Result<(), SyntaxError> {
    let first_return = lines.iter().position(|line| line.is_early_return());
    let (bound, result) = match (first_return, lines.split_last()) {
        (Some(first_return), _) => (&lines[..first_return], None),
        (None, Some((&Statement::Value(result), before))) => (before, Some(result)),
        (None, _) => (lines, None),
    };
    reject_discarded_values(tree, bound, source)?;
    for line in bound {
        if let Statement::Value(value) | Statement::Binding { value, .. } = *line {
            expression(tree, value, source, Placement::Whole)?;
        }
    }
    if let Some(first_return) = first_return {
        let (Statement::Else {
            condition,
            early_return,
            ..
        }
        | Statement::If {
            condition,
            early_return,
            ..
        }) = lines[first_return]
        else {
            unreachable!("the line found leaves")
        };
        expression(tree, condition, source, Placement::Inner)?;
        return_expressions(tree, early_return, source)?;
        return lines_expressions(tree, &lines[first_return + 1..], source);
    }
    result.map_or(Ok(()), |result| {
        expression(tree, result, source, Placement::Whole)
    })
}

/// Refuse a pattern-only form anywhere in `expr`, and a leaving arm where
/// `expr` is not the `whole` of a line's value, or a branch of one.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each kind of expression, to reach every one it holds"
)]
fn expression(
    tree: &Tree,
    expr: ExprId,
    source: &str,
    whole: Placement,
) -> Result<(), SyntaxError> {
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
        ExprKind::Range { .. } => Err(SyntaxError::new(span, "a range stands only in a pattern")),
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
        ExprKind::Lambda(_, body) | ExprKind::Section(body) => {
            expression(tree, body, source, Placement::Whole)
        }
        ExprKind::Paren(inner) => expression(tree, inner, source, whole),
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source),
        ExprKind::Binary {
            op: operator @ (BinaryOp::And | BinaryOp::Or),
            left,
            right,
        } => {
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
            tree.try_for_each_child(expr, |inner| {
                expression(tree, inner, source, Placement::Inner)
            })
        }
        ExprKind::Arms(arms) => Err(SyntaxError::new(
            tree[arms]
                .first()
                .map_or(span, |arm| tree[arm.pattern].span()),
            "arms stand after an `is`, which says what they match: `value is (P then a` … `)`",
        )),
        // An arm is a branch, which may leave where a line could.
        ExprKind::Match(value, arms) => {
            expression(tree, value, source, Placement::Inner)?;
            for arm in &tree[arms] {
                if let Some(guard) = arm.guard {
                    expression(tree, guard, source, Placement::Inner)?;
                }
                let returns = matches!(tree[arm.body].kind, ExprKind::Return(_));
                if returns && whole == Placement::Inner {
                    return Err(SyntaxError::new(
                        tree[arm.body].span,
                        "an arm leaves only where its `is` is a line's value, or a body's answer",
                    )
                    .help(
                        "bind what the `is` answers on a line of its own, and use the name here",
                    ));
                }
                if returns {
                    return_expressions(tree, arm.body, source)?;
                } else {
                    expression(tree, arm.body, source, whole)?;
                }
            }
            Ok(())
        }
        // A branch may leave, as a body may.
        ExprKind::If { condition, yes, no } => {
            expression(tree, condition, source, Placement::Inner)?;
            expression(tree, yes, source, whole)?;
            expression(tree, no, source, whole)
        }
        ExprKind::Return(_) => Err(SyntaxError::new(
            span,
            "`return` stands only in a leaving line, `c else return x` or `if c return x`, \
             or an arm, `P return x`",
        )),
        _ => tree.try_for_each_child(expr, |inner| {
            expression(tree, inner, source, Placement::Inner)
        }),
    }
}

/// Whether an expression is a line's whole value or a branch of one, or within one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Placement {
    Whole,
    Inner,
}

/// Refuse a pattern-only form in what `early_return` leaves with.
fn return_expressions(tree: &Tree, early_return: ExprId, source: &str) -> Result<(), SyntaxError> {
    match tree[early_return].kind {
        ExprKind::Return(value) => expression(tree, value, source, Placement::Whole),
        _ => Err(SyntaxError::new(
            tree[early_return].span,
            "a leaving line leaves by `return` a value",
        )),
    }
}

/// Whether `expr` is a test, or a chain of `&` ending in one.
fn is_test(tree: &Tree, expr: ExprId) -> bool {
    match tree[tree.bare(expr)].kind {
        ExprKind::Is(..) => true,
        ExprKind::Binary {
            op: BinaryOp::And,
            right,
            ..
        } => is_test(tree, right),
        _ => false,
    }
}

/// Whether `expr` names a constructor, alone or applied: what an
/// alternative after `is` would be.
fn is_constructor(tree: &Tree, expr: ExprId, source: &str) -> bool {
    match tree[tree.bare(expr)].kind {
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
        ExprKind::Lambda(..) | ExprKind::Section(_) => None,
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
